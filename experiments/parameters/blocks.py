"""Finite evaluations and prices for the order-three tradeoff (#304).

Run python3 -B experiments/parameters/blocks.py. The interpreter uses
named closures. Its two lookup tables are the ground cycle and its
successor. It never calls Lean or consults a normalized expression.
"""
from itertools import product

from check import readings


def var(name):
    return ("var", name)


def call(fn, arg, high=False):
    return ("app", high, fn, arg)


def bind(name, annotation_size, body):
    return ("lam", name, annotation_size, body)


def spread(fn, width):
    if width == 0:
        return fn
    return ("arr", *(spread(call(fn, ("bit", d)), width - 1) for d in (0, 1)))


def blocks(fn, depth, h, b):
    if h == 0:
        assert depth <= b
        return spread(fn, depth)
    length = min(depth, b)
    names = [(h, i) for i in range(length)]
    for name in names:
        fn = call(fn, var(name))
    body = blocks(fn, depth - length, h - 1, b)
    for name in reversed(names):
        body = bind(name, 5, body)
    emit = bind("g", 6 * length + 1, spread(var("g"), length))
    return call(emit, body, length > 0)


def build(n, i, h, b):
    # The closed prefix selects the right branch at precisely i.
    fn = var("P")
    for _ in range(n - i):
        fn = call(fn, ("bit", 0))
    if i == 0:
        return fn
    return blocks(call(fn, ("bit", 1)), i - 1, min(h, n), b)


def evaluate(expr, env):
    if expr[0] == "var":
        return env[expr[1]]
    if expr[0] == "bit":
        return expr[1]
    if expr[0] == "lam":
        return lambda value: evaluate(expr[3], {**env, expr[1]: value})
    if expr[0] == "app":
        return evaluate(expr[2], env)(evaluate(expr[3], env))
    assert expr[0] == "arr"
    return (evaluate(expr[1], env), evaluate(expr[2], env))


def profile(expr, price):
    # Count raw nodes including annotations. Also return uses, leaves and weight.
    if expr[0] == "var":
        return (price if expr[1] == "P" else 1, 0, 1, 1)
    if expr[0] == "bit":
        return (5, 0, 1, 1)
    if expr[0] == "lam":
        cost, uses, leaves, weight = profile(expr[3], price)
        return (cost + 1 + expr[2], uses, leaves, weight)
    high = expr[0] == "app" and expr[1]
    x, h, a, u = profile(expr[-2], price)
    y, k, c, v = profile(expr[-1], price)
    return (x + y + 1, h + k + high, a + c, u * v if high else u + v)


def lookup(n, delta, i=0, cell=0):
    if i == n:
        return (0, 0) if cell + delta == 2**n else cell + delta
    return lambda bit: lookup(n, delta, i + 1, cell + (bit << i))


def inspect(n, h, b, *, adaptive=False):
    assert n <= (h + 1) * b
    assert not adaptive or b > 0
    left, right = readings(n)
    u, v, plain, moved, counts = [], [], [], [], []
    for i in range(n + 1):
        cap = max(i - 2, 0) // b if adaptive else h
        expr = build(n, i, cap, b)
        u.append(evaluate(expr, {"P": lookup(n, 0)}))
        v.append(evaluate(expr, {"P": lookup(n, 1)}))
        cost, count, leaves, weight = profile(expr, 1)
        assert count <= h
        if adaptive:
            assert count == cap
        assert 2 ** max(i - 1, 0) <= weight <= leaves ** (count + 1)
        assert 2 * weight <= 2**leaves
        assert cost <= (24 * n + 2) * 2**b
        plain.append(cost)
        # Conservatively price P by the proved upper bound for the whole shift.
        moved.append(profile(expr, 80 * n + 23)[0])
        assert moved[-1] <= (104 * n + 24) * 2**b
        counts.append(count)
    bare, inp, out = u[0], v[0], (u[0], u[0])
    for a, x in zip(u[1:], v[1:]):
        bare, inp, out = (bare, a), (inp, x), (a, out)
    assert (bare, inp, out) == (left, right, right)
    header = 6 * n + 1
    data = header + (80 * n + 23) + 1 + sum(plain)
    proof = 2 * header + 3 * (sum(moved) + n) + sum(plain) + plain[0] + n + 1 + 4
    assert data + proof <= 512 * (n + 1)**2 * 2**b
    if n:
        assert 2**(n - 1) <= max(plain) ** (h + 1)
    for k in range(8):
        assert 2**k * n**2 <= (sum(plain) + n + 2**k * n
                               + 2 * k * 2**k * (sum(counts) + n))
    return sum(plain), sum(counts), data + proof


def allocations(n, b):
    # Independent necessary conditions from the per-hole power inequalities.
    # The box includes every proposed minimum. No claims about enumerating types.
    demand = [2 ** max(i - 1, 0) for i in range(n + 1)]
    powers = [(2**b) ** (j + 1) for j in range(n + 1)]
    least = [n + 1] * (n + 1)
    total = (n + 1)**2
    tried = 0
    for uses in product(range(n + 1), repeat=n + 1):
        tried += 1
        if all(powers[j] >= d for j, d in zip(uses, demand)):
            least = list(map(min, least, uses))
            total = min(total, sum(uses))
    assert least == [max(i - 2, 0) // b for i in range(n + 1)]
    assert total == sum(least)
    assert total == inspect(n, n, b, adaptive=True)[1]
    assert n**2 <= n + 2 * (total + n) * b and total * b <= n**2
    return tried


def pooled_frontier(n, b):
    # Compute the sum directly. Test every dual bound and attainment in [0,n].
    total = sum(max(0, i - 2) // b for i in range(n + 1))
    assert total == sum(max(0, i - 2) // b for i in range(n + b + 1)) - max(n - 1, 0)
    assert 2 * total == max(2 * k * (n - 1) - k * (k + 1) * b for k in range(n + 1))
    if n == 0:
        return
    for h in range(n + 1):
        if n <= (2 * h + 1) * b:
            assert total <= h * n
        if total <= h * n:
            assert n <= (2 * h + 1) * b + 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    trials = 0
    for n in range(10):
        for h in range(n + 3):
            width = (n + h) // (h + 1)
            for b in (width, width + 1):
                totals = inspect(n, h, b)
                if n == 9 and h in (0, 1, 2, 4, 8) and b == width:
                    print(f"depth {n}, cap {h}, block {b}, fillings {totals[0]}, "
                          f"uses {totals[1]}, total estimate {totals[2]}")
                trials += 1
    print(f"PASS {trials} tests, including empty blocks, uneven splits and caps above depth")

    tried = sum(allocations(n, b) for n in range(1, 6) for b in range(1, n + 2))
    print(f"PASS {tried} allocation tests for 20 pairs of depth and width")
    for n in range(65):
        for width in range(1, 66):
            pooled_frontier(n, width)
    print("PASS 4225 pooled sum and maximizing-index tests")
    for width in (1, 2, 3, 5, 9):
        totals = inspect(9, 9, width, adaptive=True)
        print(f"adaptive at depth 9, block {width}, fillings {totals[0]}, "
              f"uses {totals[1]}, total estimate {totals[2]}")
