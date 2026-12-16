"""Independent small models for #304. Use python3 experiments/parameters/check.py.

Trees are tuples with integer leaves. No Lean or decision test is called.
The finite search uses only images of the form Y_j or Y_j -> Y_j.
"""

from itertools import product


def pair(u):
    return (u, u)


def tree(leaves):
    if len(leaves) == 1:
        return leaves[0]
    half = len(leaves) // 2
    return (tree(leaves[:half]), tree(leaves[half:]))


def act(a, images):
    if isinstance(a, int):
        return images[a]
    return (act(a[0], images), act(a[1], images))


def frontier(a, depth):
    if not depth:
        return [a]
    return frontier(a[0], depth - 1) + frontier(a[1], depth - 1)


def readings(n):
    # Enumerate all paths in a hole from left to right. Their first
    # choice is the low bit, after the prefix selecting this hole.
    left, right = 0, pair(0)
    for j in range(1, n + 1):
        leaves = []
        for bits in product((0, 1), repeat=j - 1):
            address = 1 + sum(bit << k for k, bit in enumerate(bits, 1))
            leaves.append(address << (n - j))
        middle = tree(leaves)
        left, right = (left, middle), (middle, right)
    return left, right


def symbols(a):
    if isinstance(a, int):
        return 1
    return 1 + symbols(a[0]) + symbols(a[1])


def increment(cell, n, carry):
    """Evaluate the two selector gates on a complete low-bit-first word."""
    def select(bit, x, y):
        return (x, y)[bit]

    total = 0
    for i in range(n):
        digit = (cell >> i) & 1
        result = select(carry, select(digit, 0, 1), select(digit, 1, 0))
        carry = select(carry, 0, select(digit, 0, 1))
        total += result << i
    return select(carry, total, pair(total))


def check_costs(n, step, left, right, holes):
    # Count actual nodes in both lists, both copies of the header
    # and the one-rule proof. The pattern arrows are implicit in the data.
    d = len(step)
    images = sum(symbols(y) + 1 for y in step)
    sizes = [symbols(x) for x in holes]
    data = d + images + sum(sizes)
    premise = act(left, step)
    proof = d + symbols(premise) + symbols(right) + 2
    assert premise == right
    assert data == 5 * d + 1 - n
    assert proof == 5 * d + 4
    assert data + proof == 10 * d + 5 - n
    assert all(2 * i + 1 <= size for i, size in enumerate(sizes[1:]))
    assert sum(sizes) >= n**2 + 1
    if n:
        assert 3 * n**2 + 2 * n + 9 + 4 * min(d, 3) <= data + proof

    # Recover the names in orbit order, independent of numbering.
    orbit, x = [], holes[0]
    for _ in range(d):
        orbit.append(x)
        x = act(x, step)
    assert sorted(orbit) == list(range(d))
    assert x == pair(orbit[0])
    index = [None] * d
    for j, name in enumerate(orbit):
        index[name] = j
    level = holes[0]
    for i, hole in enumerate(holes[1:]):
        power = d >> (i + 1)
        # Translate each leaf directly along the orbit. None may wrap.
        move = [orbit[j + power] if j + power < d else None for j in index]
        assert act(level, move) == hole
        level = level, hole
    assert level == left


def check_cycle(n):
    length = 2**n
    left, right = readings(n)
    assert sorted(frontier(left, n)) == list(range(length))
    step = list(range(1, length)) + [pair(0)]
    assert act(left, step) == right
    assert [increment(j, n, 0) for j in range(length)] == list(range(length))
    assert [increment(j, n, 1) for j in range(length)] == step
    assert symbols(left) == 2 * length - 1
    assert symbols(right) == 2 * length + 1
    fillings = []
    node = left
    for _ in range(n):
        node, hole = node
        fillings.append(hole)
    assert symbols(node) + sum(map(symbols, fillings)) == 2 * length - 1 - n
    assert len(set(frontier(right, n))) == length
    holes = [node, *reversed(fillings)]
    check_costs(n, step, left, right, holes)
    perm = list(reversed(range(length)))
    renamed = [act(step[x], perm) for x in perm]
    check_costs(n, renamed, act(left, perm), act(right, perm), [act(x, perm) for x in holes])
    step[-1] = 0
    assert act(left, step) != right


def search(m):
    # A necessary equation after cancellation, with X_0 = Y_i.
    # Enumerate both substitutions and check commutation on every
    # variable by actual tree substitution. No orbit bound is used.
    names = list(range(m))
    images = names + [pair(i) for i in names]
    trials = commuting = 0
    hits = set()
    for s in product(images, repeat=m):
        for t in product(images, repeat=m):
            trials += 1
            if any(act(s[i], t) != act(t[i], s) for i in names):
                continue
            commuting += 1
            for i in names:
                left, right = i, pair(i)
                for d in range(1, 5):
                    left, right = act(left, s), act(right, t)
                    if left == right:
                        hits.add(d)
    assert trials == (2 * m) ** (2 * m)
    assert hits == set(range(1, m + 1))
    print(f"width {m}: {trials} pairs, {commuting} commuting, delays {sorted(hits)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    for depth in range(11):
        check_cycle(depth)
    print("PASS cycle and renaming, exact costs, hole bounds, selector carries, subtrees and broken wrap at depths 0 through 10")
    for width in range(1, 4):
        search(width)
