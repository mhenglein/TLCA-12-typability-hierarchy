"""E002. Compare two finite calculations with direct bounded derivations."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from math import inf
from pathlib import Path


def matrix(n):
    return [[None] * n for _ in range(n)]


# None means empty, otherwise store the two extrema (no claim about gaps).
def union(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return min(a[0], b[0]), max(a[1], b[1])


def add(a, b):
    if a is None or b is None:
        return None
    return a[0] + b[0], a[1] + b[1]


def star(a):
    if a is None:
        return 0, 0
    return (-inf if a[0] < 0 else 0, inf if a[1] > 0 else 0)


def put(table, x, y, a):
    table[x][y] = union(table[x][y], a)


def multiply(a, b):
    n = len(a)
    out = matrix(n)
    for x in range(n):
        for k, left in enumerate(a[x]):
            if left is not None:
                for y, right in enumerate(b[k]):
                    put(out, x, y, add(left, right))
    return out


def steps(n, forks, asks):
    links = matrix(n)
    for i in range(n):
        put(links, i, i, (0, 0))
    for x, y in asks:
        put(links, x, y, (1, 1))
    for _ in range(2 * n * n + 1):
        # Reflexive factors retain the old links.
        fresh = multiply(links, links)
        for x, row in enumerate(links):
            for y, value in enumerate(row):
                if value is not None:
                    put(fresh, y, x, (-value[1], -value[0]))
        for p, a, b in forks:
            for q, c, d in forks:
                put(fresh, a, c, links[p][q])
                put(fresh, b, d, links[p][q])
        for row in fresh:
            for i, value in enumerate(row):
                if value is not None and value[0] != value[1]:
                    row[i] = (-inf, inf)
        if fresh == links:
            break
        links = fresh
    else:
        raise RuntimeError("link saturation did not stabilize")
    children = matrix(n)
    for x, a, b in forks:
        children[x][a] = children[x][b] = (0, 0)
    return multiply(multiply(links, children), links)


def eliminate(table):
    vs = range(len(table))
    for v in vs:
        loop = star(table[v][v])
        old = table
        table = [[union(old[x][y], add(add(old[x][v], loop), old[v][y]))
                  for y in vs] for x in vs]
    return table


def prototype(step):
    # Original short-walk conjecture. This shares link code with elimination.
    table = step
    for _ in range(1, len(step)):
        table = multiply(table, step)
        for x, row in enumerate(step):
            for y, value in enumerate(row):
                put(table, x, y, value)
    return table


def classify(table, short=False):
    signs = {}
    for x, row in enumerate(table):
        entry = row[x]
        if entry is None:
            continue
        if entry[0] <= 0 <= entry[1]:
            return "never"
        signs[x] = entry[0] > 0
    result = "zero"
    for x, s in signs.items():
        for y, t in signs.items():
            if s != t and table[x][y] is not None:
                if short and table[y][x] is not None:
                    return "never"
                result = "one"
    return result


def direct(n, forks, asks, bound):
    """Independent derivations with every intermediate weight in [-bound,bound]."""
    edges = {(x, 0, x) for x in range(n)} | {(x, 1, y) for x, y in asks}
    children = defaultdict(list)
    for x, left, right in forks:
        children[x].append((left, right))
    while True:
        extra = set()
        for x, i, y in edges:
            extra.add((y, -i, x))
            for xs in children[x]:
                for ys in children[y]:
                    extra.update((u, i, v) for u, v in zip(xs, ys))
            extra.update((x, i+j, z) for t, j, z in edges
                         if y == t and abs(i+j) <= bound)
        if extra <= edges:
            break
        edges |= extra
    paths = {(x, 0, z) for x, pairs in children.items() for pair in pairs for z in pair}
    while True:
        extra = set()
        for x, i, y in paths:
            extra.update((x, i+j, z) for t, j, z in paths | edges
                         if y == t and abs(i+j) <= bound)
            extra.update((z, i+j, y) for z, j, t in edges
                         if t == x and abs(i+j) <= bound)
        if extra <= paths:
            break
        paths |= extra
    cycles = [(x, i) for x, i, y in paths if x == y]
    if any(i == 0 for x, i in cycles):
        return "zero_return"
    reach = {(x, y) for x, i, y in paths}
    if any(i*j < 0 and (x, y) in reach for x, i in cycles for y, j in cycles):
        return "opposite"
    return "UNKNOWN"


def subsets(items):
    xs = list(items)
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def graphs():
    for forks in subsets(product(range(2), repeat=3)):
        for asks in subsets(product(range(2), repeat=2)):
            yield 2, forks, asks


@lru_cache(maxsize=None)
def trees(size):
    if not size:
        return [0, 1]
    return [(a, b) for i in range(size) for a in trees(i) for b in trees(size-i-1)]


def graph(left, right):
    nodes, forks = {}, []

    def visit(t):
        if t not in nodes:
            if isinstance(t, tuple):
                a, b = map(visit, t)
                forks.append((len(nodes), a, b))
            nodes[t] = len(nodes)
        return nodes[t]

    request = (visit(left), visit(right))
    return len(nodes), forks, [request]


def patterns():
    for i in range(5):
        for left, right in product(trees(i), trees(4-i)):
            yield graph(left, right)


def main():
    counts = {}
    for corpus, size in ((graphs, 4096), (patterns, 2688)):
        tally = Counter()
        for data in corpus():
            step = steps(*data)
            answer = classify(eliminate(step))
            short = classify(prototype(step), short=True)
            witness = direct(*data, bound=4)
            conflict = ((witness == "zero_return" and answer != "never") or
                        (witness == "opposite" and answer == "zero"))
            if answer != short or conflict:
                raise ValueError((data, answer, short, witness))
            tally[answer + "/" + witness] += 1
        if sum(tally.values()) != size:
            raise ValueError("incomplete corpus")
        counts[corpus.__name__] = dict(tally)
    path = Path(__file__).resolve().parents[2] / "results/finite-shifts/counts.json"
    if counts != json.loads(path.read_text()):
        raise ValueError(counts)
    print(json.dumps({"status": "PASS", "summary": "6784 comparisons agree, bounded silence remains UNKNOWN",
                      "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
