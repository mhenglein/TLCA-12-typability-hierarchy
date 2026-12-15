"""A direct construction of the panels in the two-action proof of #304.

The earlier moving.py tests different allocations and carries. This implementation
uses its small syntax library. It spells out every row, even unused symbols.
"""

from moving import (A, abstract, app, arr, bit, branch_carry, inspect, kind,
                    sym, var)


def inputs(a):
    return tuple(var(i) for i in reversed(range(a)))


def close(a, f):
    return abstract(a, app(f, *inputs(a)))


def collapse(a, f):
    return abstract(a, arr(*(app(f, *inputs(a), bit(i)) for i in (0, 1))))


def fork(d, x, y):
    return arr(x, y) if d else arr(y, x)


def fold(d, xs):
    y = arr(xs[-1], xs[-1]) if d else xs[-1]
    for x in xs[-2::-1]:
        y = fork(d, x, y)
    return y


def shorten(xs, end):
    return [collapse(i, x) for i, x in zip(reversed(range(len(xs) - 1)), xs)] + end


def rim(a, d, x):
    path = []
    for _ in range(a):
        path.append(app(x, bit(1-d)))
        x = app(x, bit(d))
    return path + [x]


def clock(n):
    """Return register arities, ordered fillings and both action dictionaries."""
    assert n > 0
    if n == 1:
        x = sym(0)
        return {0: 1}, [app(x, bit(i)) for i in (0, 1)], {0: branch_carry(1, x)}, {0: x}
    m = (n-1).bit_length()
    q, length = n-m, 2**m
    h = q-1
    assert 0 < q < length <= 2*n
    regs, s, t = {}, {}, {}

    def reserve(widths):
        result = []
        for a in widths:
            key = len(regs)
            regs[key] = a
            result.append(sym(key))
        return result

    names = reserve([q]*length)
    for i, x in enumerate(names):
        s[i] = names[i+1] if i+1 < length else branch_carry(q, names[0])
        t[i] = x
    arrays = [rim(q, 0, x) for x in names]
    rows = [[rim(h, d, app(x, bit(d))) for d in (0, 1)] for x in names]

    def face(a, p, d):
        if a+1 < p < length:
            return rows[p][d]
        c = int(p == length)
        x = arrays[p % length]
        if c != d:
            return rim(a, d, x[0])
        return x[1:a+1] + [fold(d, x[a+1:])]

    for a in reversed(range(h)):
        next_arrays, next_rows = [], []
        for p in range(length):
            x = reserve(list(reversed(range(a+1))) + [0]*(h-a+1))
            y = [reserve(list(reversed(range(a))) + [0]) for _ in (0, 1)]
            next_arrays.append(x)
            next_rows.append(y)
            for b, col in enumerate((t, s)):
                old = arrays[min(p, a+1)+b]
                images = shorten(old[:a+2], old[a+1:])
                for d in (0, 1):
                    side = face(a+1, p+b, d)
                    images += shorten(side[:-1], [fork(d, *side[-2:])])
                for (_, k), term in zip(x + y[0] + y[1], images, strict=True):
                    col[k] = close(regs[k], term)
        arrays, rows = next_arrays, next_rows
    path = [arr(face(0, p, 0)[0], face(0, p, 1)[0]) for p in range(length+1)]
    fills = arrays[0][::-1]
    while len(path) > 2:
        mid = len(path)//2
        fills.append(path[mid])
        path = [arr(path[i], path[i+mid]) for i in range(mid+1)]
    assert endpoints(fills) == tuple(path)
    assert len(fills) == n+1
    assert len(regs) == length*(1+sum(2*a+h+4 for a in range(h)))
    assert sum(2**a for a in regs.values()) == length*(6*2**h-4+h*(h+1)//2)
    return regs, fills, s, t


def endpoints(fills):
    left, right = fills[0], arr(fills[0], fills[0])
    for x in fills[1:]:
        left, right = arr(left, x), arr(x, right)
    return left, right


def check(data):
    regs, fills, s, t = data
    ctx = {k: kind(a) for k, a in regs.items()}
    assert regs.keys() == s.keys() == t.keys()
    for term in fills:
        assert inspect(term, ctx)[0] == A
    for k in regs:
        for col in (s, t):
            assert inspect(col[k], ctx)[0] == ctx[k]
