"""Finite controls on grouped substitutions for the delay question in #304.

All images are literal unshared syntax, with no beta reduction for costing.
Check equations on open normal forms, including the new terminal condition.
"""

from clock import clock, endpoints
from moving import change, kind, sym
from packed import examples, inspect, pack, read


def compose(s, t):
    return {k: change(x, free=t) for k, x in s.items()}


def group(data, k):
    regs, fills, s, t = data
    assert k > 0
    p = {i: sym(i) for i in regs}
    for _ in range(k-1):
        p = compose(p, t)
    return regs, fills, compose(p, s), compose(p, t)


def test(data, n, g, b):
    regs, fills, s, t = data
    total = examples(data, 2**(b+28)*(n+1)**12)
    ctx = {k: kind(a) for k, a in regs.items()}
    for k in regs:
        # In the packed case t^g is an expanded table. Test with the
        # neutral register itself so that all arguments remain open.
        assert read(sym(k), *([t]*g)) == read(sym(k), *([t]*(g+1)))
    right = endpoints(fills)[1]
    v = inspect(change(right, free=t), ctx)[1]
    c = max(inspect(x, ctx)[1] for x in t.values())
    assert v*c**(g-1) >= 2**(n+1)+1
    assert total >= v and total >= c
    return total


def run():
    raw, packed, slots, powers, early = 0, 0, 0, 0, 0
    for n in range(1, 10):
        data = clock(n)
        regs, _, _, t = data
        ctx = {k: kind(a) for k, a in regs.items()}
        q = n-(n-1).bit_length()
        h = q-1
        p = {i: sym(i) for i in regs}
        bound = 6*q+1
        if h:
            # A further step really can change a variable after h−1 steps.
            assert any(read(sym(k), *([t]*(h-1))) != read(sym(k), *([t]*h))
                       for k in regs)
            early += 1
        for i in range(n+1):
            bound_end = (q+2)*(bound+1)+6*q
            assert bound_end <= 32*(n+1)**2*2**i
            for term in p.values():
                assert inspect(term, ctx)[1] <= bound_end
                powers += 1
            p = compose(p, t)
            bound = 2*bound + 18*q + 13
        for g in range(1, n+2):
            b = (n+g-1)//g
            current = group(data, b)
            cost = test(current, n, g, b)
            raw += 1
            slots += len(regs)
            if n <= 5:
                encoded, _ = pack(current, n+2)
                test(encoded, n, g, b)
                packed += 1
            if g in (1, 2, n):
                print("n", n, "g", g, "b", b, "unpacked", cost)
    print("PASS", raw, "groups,", slots, "open images,", packed,
          "packed groups,", powers, "raw powers,", early, "strict transients")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    run()
