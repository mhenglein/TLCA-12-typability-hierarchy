"""Small syntax checks for two levels of tables and a digit dictionary.

The only free constructor is Z. Arguments to Z are compared as *open*
normal forms, including the binders of the argument itself. The checks
interpret explicit simply kinded expressions, independently of Lean.
"""

from itertools import product
import sys

from clock import endpoints
from moving import A, B, app, arr, bit, change, lam, lift, sym, var
from packed import read
from tapes import blank, choose, expand, first, pair, power, push, shape, symbols, word


def lambdas(kinds, body):
    for k in reversed(kinds):
        body = lam(k, body)
    return body


def times(f, n, x):
    for _ in range(n):
        x = app(f, x)
    return x


def radix(k, f, b, count, exponent):
    """Let each of b names stand for a function transforming a partial iterate."""
    assert 2 <= b and 0 <= exponent < b**count
    end = k, k
    # Shift the dictionary through its own binders only in the caller.
    digits = [lam(end, lam(k, times(var(2), j, times(var(1), b, var(0)))))
              for j in range(b)]
    code = lam(k, var(0))
    for i in reversed(range(count)):
        d = exponent // b**i % b
        code = app(var(b-1-d), code)
    body = app(lambdas([(end, end)]*b, code), *digits)
    return app(lam(end, body), f)


def radix_price(k, f_price, b, count):
    # The sum over all j of 2 j in F^j is b (b-1).
    s = symbols(k)
    return (f_price + 2*s + 3 + s + 2 + 2*count
            + b*(4*s+5 + 3*s+4 + 2*b) + b*(b-1))


def advance(x, b, reverse):
    if reverse:
        return b, x
    return (choose(B, b, x, choose(B, x, bit(1), bit(0))),
            choose(B, b, bit(0), x))


def scan(h, x, b, reverse, flag):
    """A selector for the channel precedes the output index."""
    w, u = word(h), (word(h), B)
    # accumulator type W -> B -> B -> U (path, incoming state, channel, index)
    k = w, (B, (B, u))
    v = app(lift(x, 4), var(3))
    emit, carry = advance(v, var(2), reverse)
    leaf = lambdas([w, B, B, w], choose(B, var(1), emit, carry))

    f, path, state, which, index = (var(i) for i in reversed(range(5)))

    def child(d, incoming, want, at):
        return app(f, app(push(h), bit(d), path), incoming, bit(want), at)

    cut = app(push(h), bit(0), index)
    a = int(reverse)
    middle = child(a, state, 1, blank(h))
    emitted = [child(d, state if d == a else middle, 0, cut) for d in (0, 1)]
    out = choose(B, first(h, index), *emitted)
    passed = child(1-a, middle, 1, blank(h))
    step = lambdas([k, w, B, B, w], choose(B, which, out, passed))
    run = power(k, step, 2**h, h+1)
    return app(run, leaf, blank(h), b, bit(flag))


def rebuild(h, x):
    return expand((word(h), B), scan(h, x, bit(0), False, False))


def add(h, x):
    return expand((word(h), B), scan(h, x, bit(1), False, False))


def full(h, x):
    return app(scan(h, x, bit(1), False, True), blank(h))


def insert(h, x, d):
    return scan(h, x, bit(d), True, False)


def solution(h, n):
    width = 2**h
    assert 0 < n <= 2**width
    d = h//3 + 1
    b, count = 2**d, width//d+1
    w = word(h)
    u = w, B
    z = u, A
    zero, register = lam(w, bit(0)), sym("Z")
    pad = radix(u, lam(u, insert(h, var(0), 1)), b, count, 2**width-n)
    base = lam(u, app(register, rebuild(h, app(pad, var(0)))))
    initial = app(base, zero)
    fork = lam(z, lam(u, arr(*(app(var(1), insert(h, var(0), a)) for a in (0, 1)))))
    one = insert(h, zero, 1)
    fills = [initial] + [app(radix(z, fork, b, count, i), base, one) for i in range(n)]
    action = lam(u, app(full(h, var(0)), app(register, add(h, var(0))),
                        arr(initial, initial)))
    return z, fills, action


def price(n, h, check):
    z, fills, action = solution(h, n)
    k, cost, height, occ = shape(action, z)
    assert (k, occ) == (z, 3) and height <= 7
    total = symbols(z) + cost + 1
    for x in fills:
        k, cost, height, occ = shape(x, z)
        assert (k, occ) == (A, 1) and height <= 7
        total += cost
    left, right = endpoints(fills)
    a = shape(change(left, free={'Z': action}), z)
    b = shape(right, z)
    assert a[0] == b[0] == A and max(a[2], b[2]) <= 7
    total += 2*symbols(z) + 3*a[1] + b[1] + 4
    if check:
        assert read(left, {'Z': action}) == read(right)
    print("PASS", "height", h, "depth", n, "cost", total,
          "open endpoints" if check else "shape and cost only")


def digits():
    # Test unequal and leading zero digits. The unary oracle makes arrows.
    f = lam(A, arr(var(0), sym('Z')))
    cases = 0
    for base in (2, 3, 4, 5, 7):
        for count in range(4):
            for i in range(base**count):
                e = radix(A, f, base, count, i)
                k, cost, height, occ = shape(e, A)
                assert k == (A, A) and height == 3 and occ == 1
                assert cost == radix_price(A, shape(f, A)[1], base, count)
                assert read(app(e, sym('Z'))) == read(times(f, i, sym('Z')))
                cases += 1
    print("PASS", cases, "digit programs")


def table(h, xs):
    # Independent full decision tree over a fresh index. Access bits of
    # the small word individually, without applying the push operation.
    def rec(start, length, p):
        if length == 1:
            return bit(xs[start])
        q = app(var(0), *(bit((p >> i) & 1) for i in reversed(range(h))))
        half = length//2
        return choose(B, q, rec(start, half, p+1), rec(start+half, half, p+1))
    return lam(word(h), rec(0, len(xs), 0))


def operations(h):
    n = 2**(2**h)
    total = 0
    for xs in product((0, 1), repeat=n):
        x = table(h, xs)
        assert read(full(h, x)) == bit(all(xs))
        val = 1 + sum(a << i for i, a in enumerate(xs))
        ys = tuple((val >> i) & 1 for i in range(n))
        for result, expected in [(add(h, x), ys), (rebuild(h, x), xs),
                                 (insert(h, x, 1), xs[1:]+(1,)),
                                 (insert(h, x, 0), xs[1:]+(0,))]:
            # Evaluate every closed index separately, then compare the
            # actual open form with an independently expanded decision tree.
            for j in range(n):
                path = tuple((j >> i) & 1 for i in reversed(range(2**h)))
                assert read(app(result, pair(h, path))) == bit(expected[j])
                total += 1
            assert read(result) == read(table(h, expected))
    # On a variable index the constant and a table of constant leaves differ.
    zero = lam(word(h), bit(0))
    explicit = table(h, (0,)*n)
    assert read(zero) != read(explicit)
    assert read(rebuild(h, zero)) == read(rebuild(h, explicit))
    print("PASS", n, "bits,", 2**n, "tables,", total, "closed lookups and open comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    sys.setrecursionlimit(max(7000, sys.getrecursionlimit()))
    digits()
    for h in (0, 1):
        operations(h)
        for n in range(1, 2**(2**h)+1):
            price(n, h, True)
    price(5, 2, False)
