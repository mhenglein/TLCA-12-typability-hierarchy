"""Check the erased description of a proper expression on a finite grammar.

One free variable of each displayed kind is available. The independent
interpreter uses Python functions. It never normalizes or decodes a term.
"""

from moving import A, B, app, arr, bit, lam, var
from tapes import symbols

U = A, A
KINDS = (A, U, B, (U, A), (U, U), (B, A), (B, B), ((B, A), A))
assert all(k == A or (k[0] in KINDS and k[1] in KINDS) for k in KINDS)


def terms(k, n, env):
    if n == 1:
        yield ("free", k)
        for j, t in enumerate(env):
            if t == k:
                yield var(j)
        return
    for i in range(1, n-1, 2):
        if k == A:
            for a in terms(A, i, env):
                for b in terms(A, n-1-i, env):
                    yield arr(a, b)
        for t in KINDS:
            if t != A and t[1] == k:
                for a in terms(t, i, env):
                    for b in terms(t[0], n-1-i, env):
                        yield app(a, b)
    if k != A and n > 1+symbols(k[0]):
        for y in terms(k[1], n-1-symbols(k[0]), (k[0],)+env):
            yield lam(k[0], y)
    if k == A:
        for t in KINDS:
            if n > 1+symbols(t):
                for y in terms(A, n-1-symbols(t), (t,)+env):
                    yield ("all", t, y)


def zero(k):
    return 0 if k == A else (lambda _x: zero(k[1]))


def value(t, env=()):
    tag = t[0]
    if tag == "free":
        return zero(t[1])
    if tag == "bound":
        return env[t[1]]
    _, a, b = t
    if tag == "apply":
        return value(a, env)(value(b, env))
    if tag == "arrow":
        return 1+value(b, env)
    if tag == "lambda":
        return lambda x: value(b, (x,)+env)
    assert tag == "all"
    return value(b, (zero(a),)+env)


def domains(k):
    if k == A:
        return (0,)
    return (1,)+domains(k[0])+domains(k[1])


def erase(t):
    tag = t[0]
    if tag == "free":
        return (4,)
    if tag == "bound":
        return (5+t[1],)
    _, a, b = t
    if tag == "apply":
        return (0,)+erase(a)+erase(b)
    if tag == "arrow":
        return (2,)+erase(b)
    assert tag in ("lambda", "all")
    return (1 if tag == "lambda" else 3,)+domains(a)+erase(b)


def integer(xs, k):
    acc = 0
    for x in reversed(xs):
        acc = x+1+(k+7)*acc
    return acc


def run(k):
    results, codes = {}, {}
    for size in range(1, k+1, 2):
        hits = 0
        for e in terms(A, size, ()):
            key = erase(e)
            assert len(key) <= size and max(key) < size+6
            b = integer(key, k)
            assert b < (k+7)**k
            assert codes.setdefault(b, key) == key
            v = value(e)
            assert results.setdefault(key, v) == v
            hits += 1
        print("size", size, "expressions", hits, "cumulative codes", len(results),
              "distinct values", len(set(results.values())))
    # Forgetting the difference between bound variables is unsound.
    x = ("free", A)
    left, right = [app(bit(i), x, arr(x, x)) for i in (0, 1)]
    assert (value(left), value(right)) == (0, 1)
    assert erase(left) != erase(right)
    weak = lambda e: tuple(min(x, 5) for x in erase(e))
    assert weak(left) == weak(right)
    assert value(("all", A, arr(x, var(0)))) == 1
    # Arithmetic test uniformly over large dyadic buckets.
    for log in range(64, 2049):
        d = log.bit_length()
        m = log//d
        assert m+7 <= 2**(d-1) and log < d*(m+1) <= 2**m
        assert d*(m+1)*(m+7)**m <= 2**log
    print("PASS; the control that forgets bound indices fails as expected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    run(9)
