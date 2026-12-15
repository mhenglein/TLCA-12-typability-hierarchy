"""Finite checks for the binary register bound in #304.

Evaluate small decision trees directly. A leaf is unresolved or an arrow.
A node takes an argument and branches on a projection. A constant argument
stops the test immediately. Repeated queries are allowed.
"""

from itertools import product


def trees(a, h):
    yield 0
    yield 1
    if h:
        children = list(trees(a, h-1))
        yield from product(range(a), children, children)


def refine(t, a):
    """Replace one unresolved leaf by a terminal answer or a fresh query."""
    if t == 0:
        yield 1
        yield from ((i, 0, 0) for i in range(a))
    elif t != 1:
        i, l, r = t
        for x in refine(l, a):
            yield i, x, r
        for x in refine(r, a):
            yield i, l, x


def run(t, bits):
    while isinstance(t, tuple):
        choice = bits[t[0]]
        if choice >= 2:  # constant 0, constant 1, or a fresh marker
            return choice-2
        t = t[choice+1]
    return t


def transcript(t, bits):
    path = []
    while isinstance(t, tuple):
        i = t[0]
        path.append((i, bits[i]))
        t = t[bits[i]+1]
    return tuple(path)


def score(t, pure):
    paths = [transcript(t, b) for b in pure]
    first = [p not in paths[:i] for i, p in enumerate(paths)]
    hits = [run(t, b) for b in pure]
    return first+hits


def sep(t, pure):
    for x, y in product(pure, repeat=2):
        crossed = tuple(i if i == j else 4 for i, j in zip(x, y))
        assert (transcript(t, x) == transcript(t, y)) == (run(t, crossed) != 2)


def full_path(a, i=0):
    """Each refinement increases the score by one. This is a chain of trees."""
    yield 0
    if i == a:
        yield 1
    else:
        for l in full_path(a, i+1):
            yield i, l, 0
        for r in full_path(a, i+1):
            if r != 0:
                yield i, l, r


def small(a, h):
    pure = list(product(range(2), repeat=a))
    probes = list(product(range(4), repeat=a))
    chain = [sum(score(t, pure)) for t in full_path(a)]
    assert chain == list(range(1, 2**(a+1)+1))
    count = edges = changed = 0
    for t in trees(a, h):
        count += 1
        sep(t, pure)
        before = score(t, pure)
        vals = [run(t, p) for p in probes]
        for u in refine(t, a):
            edges += 1
            after = score(u, pure)
            assert all(x <= y for x, y in zip(before, after))
            if any(run(u, p) != v for p, v in zip(probes, vals)):
                assert sum(before) < sum(after)
                changed += 1
    print("arity", a, "height", h, "trees", count, "refinements", edges,
          "with changed mixed results", changed)


def cycle(a, rows, delay):
    """Try filling tables with cyclic addresses and one duplication."""
    size = 2**a
    q = [list(product(range(2), repeat=a)) for _ in range(rows)]
    slots = [(r, w) for r, row in enumerate(q) for w in row]
    if delay > len(slots):
        return False
    s = dict(zip(slots[:delay-1], slots[1:delay]))
    s[slots[delay-1]] = ("arrow", slots[0], slots[0])
    table = [dict() for _ in range(rows)]
    for (r, w), text in s.items():
        table[r][w] = text
    v = slots[0]
    for j in range(delay):
        assert v == slots[j]
        r, w = v
        v = table[r][w]
    assert v == ("arrow", slots[0], slots[0])
    return True


def check_weights():
    """Direct optimization over the raw grammar in a small collection of kinds."""
    from functools import cache

    star = "*"
    flag = star, (star, star)
    regs = [star]
    for _ in range(5):
        regs.append((flag, regs[-1]))
    kinds = {star, (star, star), flag, *regs}
    kinds.update((t, star) for t in regs[1:4])
    kinds.update((t, t) for t in regs[1:3])
    kinds.update(((flag, flag), ((regs[1], star), star)))
    domains = {t[0] for t in kinds if t != star}
    assert domains <= kinds and all(t[1] in kinds for t in kinds if t != star)

    def price(t):
        return 1 if t == star else 1 + price(t[0]) + price(t[1])

    @cache
    def best(context, size):
        # Attribute a weight only to free occurrences. For each resulting
        # kind the maximum suffices, since the rules add child weights.
        result = {}

        def offer(t, w):
            if w > result.get(t, -1):
                result[t] = w

        if size == 1:
            for t in context:
                offer(t, 0)
            for a, t in enumerate(regs):
                offer(t, 2**a)
            return result
        for i in range(1, size-1, 2):
            left, right = best(context, i), best(context, size-1-i)
            if star in left and star in right:
                offer(star, left[star] + right[star])
            for t in left:
                if t != star and t[0] in right:
                    offer(t[1], left[t] + right[t[0]])
        for t in domains:
            rest = size - 1 - price(t)
            if rest < 1:
                continue
            body = best(context | {t}, rest)
            if star in body:
                offer(star, body[star])
            for j in body:
                if (t, j) in kinds:
                    offer((t, j), body[j])
        return result

    maxima = [best(frozenset(), size)[star] for size in range(1, 26, 2)]
    assert all(w <= 2**n for n, w in enumerate(maxima))
    # The same estimate fails with a free nonregister H:J_3 => star.
    # H G has size 3 but the register argument G alone has weight 8.
    assert (regs[3], star) in kinds and 2**3 > 2**((3-1)//2)
    print("PASS", len(kinds), "kinds, sizes 1,3,...,25, maxima", maxima)
    best.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    for a, h in enumerate((0, 3, 2, 2, 1)):
        small(a, h)
    # Pure tests alone fail to detect the new query.
    assert all(run(0, (b,)) == run((0, 0, 0), (b,)) for b in (0, 1))
    assert run(0, (3,)) != run((0, 0, 0), (3,))
    ntests = 0
    for a, m, n in product(range(6), range(6), range(12)):
        fits = cycle(a, 2**m, 2**n)
        assert fits == (n <= a+m)
        assert fits == (2**n <= 2**m * (2**(a+1)-1))
        ntests += 1
    print("PASS pure-only control and", ntests, "binary layouts")
    check_weights()
