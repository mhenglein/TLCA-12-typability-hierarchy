"""Independent finite checks of word comparison and one-register packing.

Build a prefix code by *sorted intervals*, not recursive bin partitioning.
Read open beta normal forms with lexical closures, without eta-conversion.
"""

from itertools import combinations_with_replacement, product

from clock import check, clock, endpoints, inputs
from moving import A, B, abstract, app, arr, bit, change, kind, lam, normal, sym, var


default = ('bottom',)  # The closed proper type forall X.X.


def value(term, stack, columns):
    tag = term[0]
    if term == default:
        return term
    if tag == "free":
        if columns:
            return value(columns[0][term[1]], (), columns[1:])
        return term
    if tag == "bound":
        return stack[term[1]]()
    if tag == "lambda":
        return ("closure", term[1], lambda x: value(term[2], (x,)+stack, columns))
    if tag == "arrow":
        return arr(value(term[1], stack, columns), value(term[2], stack, columns))
    assert tag == "apply"
    f = value(term[1], stack, columns)
    if f[0] == "closure":
        return f[2](lambda: value(term[2], stack, columns))
    return app(f, value(term[2], stack, columns))


def reify(f, level):
    if f[0] == "closure":
        return lam(f[1], reify(f[2](lambda: ("level", level)), level+1))
    if f[0] == "level":
        return var(level-f[1]-1)
    if f[0] == "free" or f == default:
        return f
    return (f[0], reify(f[1], level), reify(f[2], level))


def read(term, *columns):
    return reify(value(term, (), columns), 0)


def layout(regs, width):
    tree, paths, cursor = {}, {}, 0
    for k in sorted(regs, key=regs.get, reverse=True):
        a = regs[k]
        if cursor + 2**a > 2**width:
            return None
        assert cursor % 2**a == 0
        path = [(cursor >> i) & 1 for i in reversed(range(a, width))]
        node = tree
        for d in path:
            assert "leaf" not in node
            node = node.setdefault(d, {})
        assert not node
        node["leaf"] = k
        paths[k] = path
        cursor += 2**a
    return tree, paths


def branch(a, x, y):
    args = inputs(a)
    return abstract(a+1, app(var(a), app(x, *args), app(y, *args)))


def pack(data, width):
    regs, fills, s, t = data
    tree, paths = layout(regs, width)
    z = sym("Z")
    enc = {k: app(z, *(bit(d) for d in path)) for k, path in paths.items()}

    def write(node, a, col):
        if "leaf" in node:
            key = node["leaf"]
            assert regs[key] == a
            return col[key]
        if not node:
            return abstract(a, default)
        assert a > 0
        return branch(a-1, *(write(node.get(d, {}), a-1, col) for d in (0, 1)))

    # This independent test uses an inert, closed proper constant for
    # unused branches, with the cost of forall X.X. It never occurs as
    # a register entry in the source. It is outside the substitution domain.
    def send(col):
        content = {k: change(term, free=enc) for k, term in col.items()}
        return {"Z": abstract(width, app(write(tree, width, content), *inputs(width)))}

    back = {"Z": write(tree, width, {k: sym(k) for k in regs})}
    return ({"Z": width}, [change(f, free=enc) for f in fills], send(s), send(t)), back


def inspect(x, ctx, stack=()):
    if x == default:
        return A, 3
    tag, *rest = x
    if tag == "free":
        return ctx[rest[0]], 1
    if tag == "bound":
        return stack[rest[0]], 1
    a, b = rest
    if tag == "lambda":
        assert a in (A, B)
        ty, count = inspect(b, ctx, (a,)+stack)
        return (a, ty), count+(2 if a == A else 6)
    t, k = inspect(a, ctx, stack)
    u, l = inspect(b, ctx, stack)
    if tag == "arrow":
        assert t == u == A
        return A, k+l+1
    assert tag == "apply" and isinstance(t, tuple) and t[0] == u
    return t[1], k+l+1


def examples(data, limit):
    regs, fills, s, t = data
    ctx = {k: kind(a) for k, a in regs.items()}
    header = sum(6*a+1 for a in regs.values())
    total = header
    for k in regs:
        for col in (s, t):
            ty, cost = inspect(col[k], ctx)
            assert ty == ctx[k]
            total += cost
        assert read(sym(k), s, t) == read(sym(k), t, s)
    for f in fills:
        ty, cost = inspect(f, ctx)
        assert ty == A
        total += cost
    left, right = endpoints(fills)
    assert read(left, s) == read(right, t)
    u, v = (change(term, free=col) for term, col in ((left, s), (right, t)))
    total += 2*header + 3*inspect(u, ctx)[1] + inspect(v, ctx)[1] + 4
    assert total <= limit
    return total


def capacity_checks():
    import math
    total = 0
    for width in range(6):
        for count in range(8):
            for arities in combinations_with_replacement(range(7), count):
                ok = layout(dict(enumerate(arities)), width) is not None
                assert ok == (sum(1 << a for a in arities) <= 1 << width)
                total += 1
    assert total == 6*math.comb(14, 7)
    return total


def controls():
    f, g = sym(0), sym(1)
    ident = {0: f}
    single, _ = pack(({0: 0}, [f], ident, ident), 1)
    z, image = sym("Z"), single[2]
    assert read(z, image) != z
    assert read(z, image, image) == read(z, image)
    s, t = {0: g, 1: g}, {0: abstract(1, app(f, var(0))), 1: g}
    assert read(f, s, t) != read(f, t, s)
    for d in (bit(0), bit(1)):
        assert read(app(f, d), s, t) == read(app(f, d), t, s)
    both, _ = pack(({0: 1, 1: 1}, [], s, t), 2)
    assert read(z, both[2], both[3]) == read(z, both[3], both[2])
    assert read(z, both[2]) != read(z, both[3])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    print("Arity multisets checked", capacity_checks(), flush=True)
    controls()
    print("PASS empty-word and high-order observation controls", flush=True)
    total = 0
    for n in range(1, 8):
        case = clock(n)
        check(case)
        packed, decode = pack(case, n+2)
        plain = examples(case, 8192*(n+1)**5)
        one = examples(packed, (2**23)*(n+1)**10)
        for a, b in zip(case[1], packed[1], strict=True):
            for length in range(3):
                for word in product((2, 3), repeat=length):
                    lhs = read(a, *(case[i] for i in word))
                    rhs = read(b, *(packed[i] for i in word), decode)
                    assert lhs == rhs
                    if not length:
                        assert lhs == normal(a)
                    total += 1
        print("n", n, "slots", len(case[0]), "panel cost", plain,
              "packed cost", one, flush=True)
    print("PASS decoded word comparisons", total)
