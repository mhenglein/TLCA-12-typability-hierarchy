"""Check local inequalities and replay a shared proof, without running the solver."""

import sys

from graph import graph, load, read_cert


def require(condition):
    if not condition:
        raise ValueError("invalid evidence")


def index(rows, i):
    require(type(i) is int and 0 <= i < len(rows))
    return rows[i]


def positive(g, rows, aligned):
    require(type(rows) is list and len(rows) == g.n)
    for row in rows:
        require(type(row) is list and len(row) == 7 and all(type(i) is int for i in row))
    for c, _, loose, level, sign, potential, mask in rows:
        base = index(rows, c)
        require(base[0] == c and base[2:] == [loose, level, sign, potential, mask])
        require(0 <= level <= g.n)
        require(loose in (0, 1) and sign in (-1, 0, 1) and 0 <= mask <= 3)
        if aligned and sign:
            require(mask == (1 if sign == 1 else 2))

    for x, y in g.asks:
        require(rows[x][0] == rows[y][0])
        require(rows[x][2] or rows[y][1] == rows[x][1] + 1)

    # Equal class/side signatures suffice for every pair of parent forks.
    first = {}
    for x, a, b in g.forks:
        c, p, loose, level, sign, h, mask = rows[x]
        for side, y in enumerate((a, b)):
            d, q, flex, rank, other, k, seen = rows[y]
            require(not loose or flex)
            key = (d, None if flex else q - p)
            require(first.setdefault((c, side), key) == key)
            require(level >= rank)
            if level == rank:
                require(not loose and not flex and sign != 0 and sign == other)
                require(g.n * sign * (p - q) + h > k)
            if aligned:
                require(mask | seen == seen)


def replay(g, proof):
    require(type(proof) is list)
    facts = []
    for line in proof:
        require(type(line) is list and line and type(line[0]) is str)
        require(all(type(i) is int for i in line[1:]))
        match line:
            case ["same", x]:
                require(0 <= x < g.n)
                fact = (x, 0, x, False)
            case ["edge", e]:
                x, y = index(g.asks, e)
                fact = (x, 1, y, False)
            case ["child", e, side]:
                require(side in (1, 2))
                fork = index(g.forks, e)
                fact = (fork[0], 0, fork[side], True)
            case ["rev", i]:
                x, a, y, strict = index(facts, i)
                require(not strict)
                fact = (y, -a, x, False)
            case ["add", i, j]:
                x, a, y, u = index(facts, i)
                z, b, w, v = index(facts, j)
                require(y == z)
                fact = (x, a + b, w, u or v)
            case ["project", i, e, f, side]:
                x, a, y, strict = index(facts, i)
                left, right = index(g.forks, e), index(g.forks, f)
                require(not strict and x == left[0] and y == right[0] and side in (1, 2))
                fact = (left[side], a, right[side], False)
            case _:
                raise ValueError("unknown rule")
        facts.append(fact)
    return facts


def verify(g, cert):
    require(type(cert) is dict)
    result = cert["least"]
    require(result in ("zero", "one", "none"))
    fields = {"least"}
    if result != "none":
        fields.add("rows")
        positive(g, cert["rows"], result == "zero")
    if result != "zero":
        fields.update(("proof", "ends"))
        facts = replay(g, cert["proof"])
        require(type(cert["ends"]) is list)
        conclusions = [index(facts, i) for i in cert["ends"]]
        if result == "none":
            (x, k, y, strict), = conclusions
            require(strict and x == y and k == 0)
        else:
            (x, i, u, a), (v, _, w, b), (y, k, z, c) = conclusions
            require(a and b and c and x == u == v and w == y == z and (i < 0 < k or k < 0 < i))
    require(cert.keys() == fields)
    return result


if __name__ == "__main__":
    try:
        print("PASS", verify(graph(load(sys.argv[1])), read_cert(sys.argv[2])))
    except (IndexError, KeyError, TypeError, ValueError, OSError) as error:
        sys.exit(f"REJECT {error}")
