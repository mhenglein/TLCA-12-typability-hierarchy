"""Order five and a word argument for #304. Small explicit syntax checks.

Generate closed operations with de Bruijn binders. Cost the raw expressions,
including both copies of kind information in the proof. Compare the complete
open normal forms by lexical evaluation. The register head stays free.
"""

from itertools import product
import sys

from clock import endpoints
from moving import A, B, app, arr, bit, change, lam, lift, sym, var
from packed import read


def word(h):
    return (B, word(h - 1)) if h else B


def symbols(k):
    return 1 if k == A else symbols(k[0]) + symbols(k[1]) + 1


def order(k):
    return 0 if k == A else max(order(k[0]) + 1, order(k[1]))


def shape(x, z, stack=()):
    tag = x[0]
    if tag == "free":
        assert x[1] == 'Z'
        return z, 1, order(z), 1
    if tag == "bound":
        k = stack[x[1]]
        return k, 1, order(k), 0
    _, a, b = x
    if tag == "lambda":
        k, c, e, u = shape(b, z, (a,)+stack)
        return (a, k), c+symbols(a)+1, max(e, order((a, k))), u
    k, c, e, u = shape(a, z, stack)
    l, d, f, v = shape(b, z, stack)
    if tag == "arrow":
        assert k == l == A
        t = A
    else:
        assert tag == "apply" and k[0] == l
        t = k[1]
    return t, c+d+1, max(e, f), u+v


def choose(k, q, f, g):
    if k == A:
        return app(q, f, g)
    return lam(k[0], choose(k[1], lift(q, 1), app(lift(f, 1), var(0)),
                             app(lift(g, 1), var(0))))


def join(k, f, g):
    return lam(B, choose(k, var(0), lift(f, 1), lift(g, 1)))


def pair(h, bits):
    assert len(bits) == 2**h
    if h == 0:
        return bit(bits[0])
    n = 2**(h-1)
    return join(word(h-1), pair(h-1, bits[:n]), pair(h-1, bits[n:]))


def low(w):
    return app(w, bit(0))


def high(w):
    return app(w, bit(1))


def blank(h):
    if not h:
        return bit(0)
    k = word(h-1)
    return app(lam(k, join(k, var(0), var(0))), blank(h-1))


def first(h, w):
    for _ in range(h):
        w = low(w)
    return w


def full(h):
    if not h:
        return lam(B, var(0))
    k = word(h-1)
    f, w = var(1), var(0)
    body = choose(B, app(f, low(w)), bit(0), app(f, high(w)))
    return app(lam((k, B), lam(word(h), body)), full(h-1))


def advance(h):
    if not h:
        return lam(B, choose(B, var(0), bit(1), bit(0)))
    k = word(h-1)
    f, w = var(1), var(0)
    hi = choose(k, app(full(h-1), low(w)), high(w), app(f, high(w)))
    return app(lam((k, k), lam(word(h), join(k, app(f, low(w)), hi))),
               advance(h-1))


def push(h):
    if not h:
        return lam(B, lam(B, var(1)))
    k = word(h-1)
    f, b, w = var(2), var(1), var(0)
    lo = app(f, first(h-1, high(w)), low(w))
    hi = app(f, b, high(w))
    return app(lam((B, (k, k)), lam(B, lam(word(h), join(k, lo, hi)))),
               push(h-1))


def both(h):
    # The left answer contains the increment and the right repeats the carry.
    if not h:
        return lam(B, join(B, choose(B, var(0), bit(1), bit(0)), var(0)))
    k = word(h-1)
    f, w = var(1), var(0)
    a, b = app(f, low(w)), app(f, high(w))
    q = first(h-1, high(a))
    carry = choose(k, q, high(a), high(b))
    inc = join(k, low(a), choose(k, q, high(w), low(b)))
    result = join(word(h), inc, join(k, carry, carry))
    return app(lam((k, word(h)), lam(word(h), result)), both(h-1))


def expand(k, x):
    if k == A:
        return x
    return lam(k[0], expand(k[1], app(lift(x, 1), var(0))))


def power(k, f, j, digits=None):
    # Endomorphism of k. Write f only once.
    end = k, k
    body = lam(k, var(0))
    double = lam(end, lam(k, app(var(1), app(var(1), var(0)))))
    if digits is None:
        bits = bin(j)[2:]
    else:
        assert 0 <= j < 2**digits
        bits = [str(j >> i & 1) for i in reversed(range(digits))]
    for b in bits:
        body = app(double, body)
        if b == "1":
            body = lam(k, app(var(1), app(lift(body, 1), var(0))))
    return app(lam(end, body), f)


def make(n, paired):
    h = (n-1).bit_length()
    w = word(h)
    z = w, A
    register = sym('Z')
    digits = h if paired else None
    padding = power(w, app(push(h), bit(1)), 2**h-n, digits)
    start = blank(h)
    if_one = app(push(h), bit(1), start)
    padded = app(padding, var(0))
    base = lam(w, app(register, expand(w, padded) if paired else padded))
    f0 = app(base, start)
    first_branch = app(var(1), app(push(h), bit(0), var(0)))
    last_branch = app(var(1), app(push(h), bit(1), var(0)))
    fork = lam(z, lam(w, arr(first_branch, last_branch)))
    fills = [f0] + [app(power(z, fork, i, digits), base, if_one) for i in range(n)]
    if paired:
        out = app(both(h), var(0))
        test, new = first(h, high(out)), expand(w, low(out))
    else:
        test, new = app(full(h), var(0)), app(advance(h), var(0))
    action = lam(w, app(test, app(register, new), arr(f0, f0)))
    return h, z, fills, action


def syntax(n, evaluate, paired):
    h, z, fills, s = make(n, paired)
    t, c, e, u = shape(s, z)
    assert (t, u) == (z, 3) and e <= 5 and order(z) <= 3
    total = symbols(z) + c + 1
    for a in fills:
        t, c, e, u = shape(a, z)
        assert (t, u) == (A, 1) and e <= 5
        total += c
    left, right = endpoints(fills)
    head = change(left, free={'Z': s})
    a, b = shape(head, z), shape(right, z)
    assert a[0] == b[0] == A and max(a[2], b[2]) <= 5
    total += 2*symbols(z) + 3*a[1] + b[1] + 4
    if evaluate:
        assert read(left, {'Z': s}) == read(right)
    if paired:
        assert total <= 16384*(n+1)*(h+1)**2
    print(n, "paired" if paired else "separate", "height", h,
          "cost", total, "checked" if evaluate else "size only")
    return total


def operators(h):
    n = 2**h
    assert read(blank(h)) == read(pair(h, [0]*n))
    for f, c in [(both(h), 48*h*h+240*h+53), (blank(h), 8*h*h+22*h+5),
                 (push(h), 17*h*h+69*h+13)]:
        assert shape(f, None)[1] == c, (h, shape(f, None)[1], c)
    for w in product((0, 1), repeat=n):
        a = pair(h, w)
        assert read(app(full(h), a)) == bit(all(w))
        c, new = 1, []
        for b in w:
            new.append(c ^ b)
            c &= b
        assert read(app(advance(h), a)) == read(pair(h, new))
        assert read(app(both(h), a)) == read(pair(h+1, new + [int(all(w))]*n))
        for b in (0, 1):
            assert read(app(push(h), bit(b), a)) == read(pair(h, w[1:]+(b,)))
    print("PASS", 2**n, "words at height", h)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    # The unshared evaluator follows long chains of lexical closures.
    sys.setrecursionlimit(max(4096, sys.getrecursionlimit()))
    for h in range(4):
        operators(h)
    for n in range(1, 9):
        syntax(n, True, False)
        syntax(n, True, True)
