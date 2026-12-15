"""Small tests of the order-four event argument, independent of its induction.

A fixed-right ground cycle supplies literal examples. Projection profiles are
checked by truth tables. A fourth-order term uses the same function on
different tables. The final control exposes an invalid uncharged bound.
"""

from itertools import product

from check import act, pair, readings
from moving import A, B, app, arr, bit, kind, lam, sym, var
from packed import read
from tapes import shape


def separating():
    total = 0
    for a in range(9):
        # An index below a projects. The last two are the two constants.
        probes = [xs+(0, 1) for xs in product(range(2), repeat=a)]
        for i, j in product(range(a+2), repeat=2):
            assert (i == j) == all(row[i] == row[j] for row in probes)
            total += 1
    print("PASS", total, "pairs of profiles with arities through eight")


def fringe(x):
    if isinstance(x, int):
        return [x]
    return fringe(x[0])+fringe(x[1])


def height(x):
    h = 0
    while not isinstance(x, int):
        h += 1
        x = x[1]
    return h


def initial(x, s):
    """First time the rightmost unresolved leaf in the initial tree changes."""
    leaf = fringe(x)[-1]
    t = 0
    while isinstance(leaf, int):
        leaf = s[leaf]
        t += 1
        assert t <= len(s)
    return t-1


def phases():
    count = 0
    for n in range(7):
        d = 2**n
        s = list(range(1, d))+[pair(0)]
        left, right = readings(n)
        for shift in range(d):
            for copies in range(3):
                a = shift
                for _ in range(copies):
                    a = pair(a)
                orbit = [a]
                for _ in range(d):
                    orbit.append(act(orbit[-1], s))
                assert orbit[-1] == pair(a)
                x = act(left, orbit)
                assert act(x, s) == act(right, orbit)
                assert sorted(initial(v, s) for v in orbit[:-1]) == list(range(d))
                # Counting only changes at the roots of the phases fails.
                if copies:
                    assert all(height(v) >= 1 for v in orbit)
                if n:
                    # The last right child is the most recent filling.
                    vals = []
                    while len(vals) < n:
                        x, f = x
                        vals.append(height(f))
                    assert all(i > j for i, j in zip(vals, vals[1:]))
                count += 1
    print("PASS", count, "rotated and wrapped examples at depths zero through six")


def binary(n, i):
    return [bit(i >> j & 1) for j in range(n)]


def calls(a):
    """Force a function of order three to receive distinct order-two inputs."""
    k = kind(a)
    z = sym('Z')
    u = (k, A)
    body = app(var(0), z)
    for i in range(1, 2**a):
        # A function returning the address i regardless of its inputs.
        constant = app(z, *binary(a, i))
        for _ in range(a):
            constant = lam(B, constant)
        body = arr(body, app(var(0), constant))
    expr = app(lam(u, body), lam(k, app(var(0), *binary(a, 0))))
    ty, size, order, _ = shape(expr, k)
    assert ty == A and order == 4
    v = read(expr)
    for i in reversed(range(1, 2**a)):
        assert v[0] == 'arrow' and v[2] == app(z, *binary(a, i))
        v = v[1]
    assert v == app(z, *binary(a, 0))
    return size


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    separating()
    phases()
    print("PASS order-four costs", [calls(a) for a in range(1, 6)])
    # A bare free register has raw cost one. The time of the first arrow
    # across all completely supplied calls on this head takes 2**a values.
    a = 6
    cycle = list(range(1, 2**a))+[pair(0)]
    size = shape(sym('Z'), kind(a))[1]
    events = {initial(i, cycle) for i in range(2**a)}
    assert size == 1 and len(events) == 64 > 2**(2*size)
    print("Negative control: a large residual kind cannot be tested for free")
