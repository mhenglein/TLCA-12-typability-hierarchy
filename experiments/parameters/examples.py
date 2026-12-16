"""Two worked examples from Exponential compression of shared type constraints.

Run with python3 -B experiments/parameters/examples.py. These are concrete
certificates, not a search for the least cost or a proof of a lower bound.
"""

from collections import Counter

from check import act, check_costs, symbols
from clock import clock, endpoints
from moving import abstract, app, arr, bit, change, kind, sym, var
from packed import examples, inspect, layout, pack, read


def fixed_right():
    # The four-position ground cycle needs only the variable rule.
    step = [1, 2, 3, (0, 0)]
    holes = [0, 2, (1, 3)]
    left = ((0, 2), (1, 3))
    right = ((1, 3), (2, (0, 0)))
    check_costs(2, step, left, right, holes)
    assert act(left, step) == right
    data = 4 + sum(map(symbols, step)) + 4 + sum(map(symbols, holes))
    line = 4 + 2*symbols(right) + 2
    assert (data, line, data + line) == (19, 24, 43)

    # The direct table reads the most significant bit first. The two
    # lambda binders have kind B. Each internal branch returns a proper type.
    p = sym("P")
    cells = [app(p, bit(i), bit(j)) for i in range(2) for j in range(2)]
    image = abstract(2, app(var(1), app(var(0), cells[1], cells[2]),
                            app(var(0), cells[3], arr(cells[0], cells[0]))))
    s, t = {"P": image}, {"P": p}
    fillings = [cells[0], cells[2], arr(cells[1], cells[3])]
    for cell, target in zip(cells, [*cells[1:], arr(cells[0], cells[0])], strict=True):
        assert read(cell, s) == target
    u0, v = endpoints(fillings)
    u = change(u0, free=s)
    assert u != v and read(u) == v
    ctx = {"P": kind(2)}

    def size(x):
        return inspect(x, ctx)[1]

    assert (size(image), sum(map(size, fillings)), size(u), size(v)) == (87, 53, 399, 69)
    total = examples(({"P": 2}, fillings, s, t), 1450)
    assert total == 1450
    print("n=2, identity right: cycle", data + line, "direct table", total)


def two_actions():
    original = clock(4)
    regs = original[0]
    assert Counter(regs.values()) == {0: 20, 2: 4}
    mass = sum(2**a for a in regs.values())
    assert mass == 36
    assert layout(regs, 5) is None
    _, paths = layout(regs, 6)
    assert Counter(map(len, paths.values())) == {6: 20, 4: 4}
    encoded, _ = pack(original, 6)
    assert encoded[0] == {"Z": 6}
    assert all(read(sym("Z"), action) != sym("Z") for action in encoded[2:])
    cost = examples(original, 8192*5**5)
    packed = examples(encoded, 2**23*5**10)
    print("n=4, both actions allowed: weight", mass, "original", cost, "packed", packed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    fixed_right()
    two_actions()
