"""Finite oracle for Q101. All ambient variables use stable names; local binders use indices."""
from __future__ import annotations

import json
from dataclasses import dataclass
from functools import cache
from itertools import product

STAR = "*"


def fun_kind(domain, result):
    return (domain, result)


UNARY = fun_kind(STAR, STAR)
HIGH = fun_kind(UNARY, STAR)
BINDERS = (STAR, UNARY, HIGH)
AMBIENT = (STAR, STAR, UNARY, HIGH)


@dataclass(frozen=True)
class Term:
    tag: str
    label: object = None
    children: tuple[Term, ...] = ()


def var(i):
    return Term("bound", i)


def free(i):
    return Term("free", i)


def arg(i):
    return Term("argument", i)


def arrow(s, t):
    return Term("arrow", children=(s, t))


def app(f, t):
    return Term("apply", children=(f, t))


def lam(k, body):
    return Term("lambda", k, (body,))


def forall(k, body):
    return Term("forall", k, (body,))


def is_binder(t):
    return t.tag in ("lambda", "forall")


def with_children(t, children):
    return Term(t.tag, t.label, tuple(children))


@cache
def kind(t, scope=()):
    if t.tag == "bound":
        return scope[t.label]
    if t.tag == "free":
        return AMBIENT[t.label]
    if t.tag == "argument":
        return STAR
    if is_binder(t):
        inside = kind(t.children[0], (t.label,) + scope)
        if t.tag == "lambda":
            return fun_kind(t.label, inside)
        assert inside == STAR
        return STAR
    left, right = (kind(x, scope) for x in t.children)
    if t.tag == "arrow":
        assert left == right == STAR
        return STAR
    assert t.tag == "apply" and isinstance(left, tuple) and left[0] == right
    return left[1]


@cache
def independent(t, local=0):
    """No index references a binder outside this subtree."""
    if t.tag == "bound":
        return t.label < local
    return all(independent(c, local + is_binder(t)) for c in t.children)


@dataclass(frozen=True)
class Call:
    symbol: Term
    children: tuple[Call, ...] = ()


@cache
def compile_tree(t):
    assert independent(t) and kind(t) == STAR
    if t.tag == "argument":
        return Call(t)
    children = []

    def visit(s, scope, root=False):
        if not root and kind(s, scope) == STAR and independent(s):
            position = len(children)
            children.append(compile_tree(s))
            return Term("cut", position)
        assert s.tag != "argument"
        inner = (s.label,) + scope if is_binder(s) else scope
        return with_children(s, (visit(c, inner) for c in s.children))

    symbol = visit(t, (), root=True)
    return Call(symbol, tuple(children))


def substitute_arguments(t, values):
    if t.tag == "argument":
        return values[t.label]
    return with_children(t, (substitute_arguments(c, values) for c in t.children))


def substitute_tree(tree, values):
    if tree.symbol.tag == "argument":
        return values[tree.symbol.label]
    return Call(tree.symbol, tuple(substitute_tree(c, values) for c in tree.children))


@cache
def realize(symbol, arity):
    """Turn cuts into ordinary lambda variables under their original binders."""
    def replace(s, depth):
        if s.tag == "cut":
            return var(depth + arity - 1 - s.label)
        return with_children(s, (replace(c, depth + is_binder(s)) for c in s.children))

    body = replace(symbol, 0)
    expected = STAR
    for _ in range(arity):
        expected = fun_kind(STAR, expected)
        body = lam(STAR, body)
    assert kind(body) == expected
    return body


def beta(body, closed_arg, depth=0):
    """Drop one binder, substituting a term with no escaping local indices."""
    if body.tag == "bound":
        if body.label == depth:
            return closed_arg
        return var(body.label - (body.label > depth))
    return with_children(body, (beta(c, closed_arg, depth + is_binder(body)) for c in body.children))


@cache
def recover(tree):
    assert tree.symbol.tag != "argument"
    body = realize(tree.symbol, len(tree.children))
    for child in tree.children:
        assert body.tag == "lambda"
        value = recover(child)
        assert independent(value)
        body = beta(body.children[0], value)
    return body


@cache
def enumerate_normal(size, scope):
    """All normal terms of this size in the finite grammar described in E001."""
    if size == 1:
        return (tuple(var(i) for i in range(len(scope))) +
                tuple(free(i) for i in range(len(AMBIENT))) + (arg(0), arg(1)))
    results = []
    for binder in BINDERS:
        for body in enumerate_normal(size - 1, (binder,) + scope):
            results.append(lam(binder, body))
            if kind(body, (binder,) + scope) == STAR:
                results.append(forall(binder, body))
    for left_size in range(1, size - 1):
        for a, b in product(enumerate_normal(left_size, scope),
                            enumerate_normal(size - 1 - left_size, scope)):
            ka, kb = kind(a, scope), kind(b, scope)
            if ka == kb == STAR:
                results.append(arrow(a, b))
            if a.tag != "lambda" and isinstance(ka, tuple) and ka[0] == kb:
                results.append(app(a, b))
    return tuple(results)


def main():
    if not __debug__:
        raise RuntimeError("This check requires Python assertions.")
    a, b = arg(0), arg(1)
    # Nested binders, rigid higher heads, dependent nonproper arguments and unused binders.
    extra = (forall(HIGH, app(var(0), lam(STAR, arrow(a, arrow(var(0), b))))),
             forall(STAR, forall(UNARY, arrow(var(1), app(var(0), a)))),
             app(free(3), lam(STAR, arrow(a, arrow(var(0), a)))),
             forall(HIGH, forall(STAR, arrow(a, b))),
             forall(STAR, arrow(forall(STAR, arrow(a, var(0))), var(0))))
    sources = [t for size in range(1, 6) for t in enumerate_normal(size, ()) if kind(t) == STAR]
    values = (free(0), free(1), arrow(free(0), free(1)), forall(STAR, var(0)),
              app(free(3), lam(STAR, var(0))))
    for t in (*sources, *extra):
        symbolic = compile_tree(t)
        for choices in product(values, repeat=2):
            original = substitute_arguments(t, choices)
            actual = compile_tree(original)
            assert actual == substitute_tree(symbolic, tuple(map(compile_tree, choices)))
            assert recover(actual) == original
    rows = len(values) ** 2
    print(json.dumps({"status": "PASS", "summary": "Commutation and exact beta recovery on every tested substitution",
                      "exhaustive_bodies": len(sources), "max_exhaustive_nodes": 5, "extra_bodies": len(extra),
                      "argument_pairs": rows, "substitutions": (len(sources) + len(extra)) * rows}))


if __name__ == "__main__":
    main()
