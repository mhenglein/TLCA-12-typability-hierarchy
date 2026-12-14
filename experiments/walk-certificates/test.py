"""Deterministic comparisons, corrupt evidence, and optional Lean replay fixtures."""

import argparse
from collections import Counter
from copy import deepcopy
import hashlib
from itertools import product
import json
from pathlib import Path
import random
import runpy

from check import verify, replay
from graph import Graph, graph, encode, read_cert
from solve import decide
from to_lean import lean

REFERENCE = "5923e485495107e01b16b4e384274b768c556a450b907b23cebe21e54468c8db"


def all_graphs():
    forks = list(product(range(2), repeat=3))
    asks = list(product(range(2), repeat=2))
    for mask in range(1 << 12):
        yield Graph(2, [f for i, f in enumerate(forks) if mask >> i & 1],
                    [a for i, a in enumerate(asks, 8) if mask >> i & 1])


def trees(n):
    if n == 0:
        yield from ("a", "b")
    for i in range(n):
        for x, y in product(trees(i), trees(n-i-1)):
            yield [x, y]


def patterns():
    for n in range(5):
        for x, y in product(trees(n), trees(4-n)):
            yield graph({"patterns": [[x, y]]})


def seeded():
    rng = random.Random(1214)
    for _ in range(3000):
        n = rng.randrange(1, 11)

        def sample(k):
            return [tuple(rng.randrange(n) for _ in range(k)) for _ in range(rng.randrange(n+1))]

        yield Graph(n, sample(3), sample(2))


def doubling(k, conflict):
    # Adapt the parameter-size family of issue #304 for proof-size testing.
    forks = []
    for i in range(k):
        x = 3*i
        forks.extend([[x, x+3, x+2], [x+1, x+2, x+4]])
    forks.append([3*k+1, 3*k, 3*k])
    asks = [[0, 1]]
    if conflict:
        asks.append([3*k+1, 3*k+1])
    return {"n": 3*k+2, "forks": forks, "asks": asks}


def cases():
    return [
        ({"n": 0, "forks": [], "asks": []}, "zero"),
        ({"patterns": []}, "zero"),
        ({"n": 1, "forks": [], "asks": [[0, 0]]}, "zero"),
        ({"patterns": [["α", ["α", "α"]]]}, "zero"),
        ({"patterns": [["A", ["B", "A"]], [["B", "B"], "B"]]}, "one"),
        ({"patterns": [[["A", ["B", "B"]], [["B", "A"], "B"]]]}, "one"),
        ({"patterns": [[["x", "x"], [["x", "x"], "x"]]]}, "none"),
        ({"patterns": [[["x", "x"], ["x", "x"]], ["x", ["x", "x"]]]}, "none"),
        ({"n": 6, "forks": [[2, 0, 5]], "asks": [[i, i+1] for i in range(5)]}, "none"),
        # Two cyclic classes joined through a neutral class, both orientations.
        ({"n": 5, "forks": [[0, 1, 2], [2, 3, 3], [3, 4, 4]],
          "asks": [[1, 0], [3, 4]]}, "one"),
        ({"n": 5, "forks": [[0, 1, 2], [2, 3, 3], [3, 4, 4]],
          "asks": [[0, 1], [4, 3]]}, "one"),
        # Separate branches of a neutral parent are allowed opposite signs.
        ({"n": 5, "forks": [[0, 1, 3], [1, 2, 2], [3, 4, 4]],
          "asks": [[2, 1], [3, 4]]}, "zero"),
        # A period must cross an arbitrarily long chain of retained forks.
        ({"n": 5, "forks": [[0, 1, 1], [1, 2, 2], [2, 3, 3], [3, 4, 4]],
          "asks": [[0, 0], [4, 3]]}, "none"),
        # Opposite signs in one SCC on two distinct loop vertices.
        ({"n": 4, "forks": [[0, 1, 2], [2, 3, 0]], "asks": [[1, 0], [2, 3]]}, "none"),
        # The two paths joining opposite loops have positive total weight.
        ({"n": 6, "forks": [[0, 1, 5], [2, 3, 4]],
          "asks": [[1, 0], [2, 3], [4, 0], [5, 2]]}, "none"),
        # A zero-weight edge in an SCC can require a nonzero potential.
        ({"n": 3, "forks": [[0, 1, 1], [1, 2, 2]], "asks": [[2, 0]]}, "zero"),
        (doubling(3, True), "none"),
        (doubling(3, False), "zero"),
    ]


def expect_reject(f, *args):
    try:
        f(*args)
    except (ValueError, KeyError, TypeError):
        return 1
    raise ValueError(("accepted corrupted evidence", args))


def corrupt():
    count = 0
    g = Graph(2, [(0, 1, 1)], [(1, 0), (0, 1)])
    c = decide(g)
    for i, line in enumerate(c["proof"]):
        for j in range(1, len(line)):
            for bad in (-1, True, False, 1.0, 10**50):
                broken = deepcopy(c)
                broken["proof"][i][j] = bad
                count += expect_reject(verify, g, broken)
    for ops in ([["same", 0], ["add", 0, 1]], [["rev", 0]],
                [["child", 0, 1], ["rev", 0]], [["child", 0, 1], ["project", 0, 0, 0, 2]],
                [["same", 1], ["same", 0], ["add", 0, 1]]):
        count += expect_reject(replay, g, ops)
    for index, edits in [(0, [(1, 0), (2, 1), (3, -1), (4, -1), (6, 0)]),
                         (1, [(3, -1), (2, 1), (4, 0)])]:
        g = Graph(2, [(0, 1, 1)], [(1, 0)])
        for j, bad in edits:
            c = decide(g)
            if c["rows"][index][j] == bad:
                bad += 10
            c["rows"][index][j] = bad
            count += expect_reject(verify, g, c)
    g = Graph(1, [], [])
    c = decide(g)
    c["rows"][0][3] = -1
    count += expect_reject(verify, g, c)
    # Erasing the two conflicting cycles from a least-one answer cannot
    # make it pass the positive order-zero checks.
    g = graph(cases()[4][0])
    c = decide(g)
    count += expect_reject(verify, g, {"least": "zero", "rows": c["rows"]})
    c["ends"][1] = c["ends"][0]
    count += expect_reject(verify, g, c)
    return count


def run(reference=None, fixtures=None):
    stats = {}
    for corpus, expected in ((all_graphs, {"none": 4068, "zero": 28}),
                             (patterns, {"zero": 2360, "one": 16, "none": 312}),
                             (seeded, {"none": 2137, "zero": 863})):
        answers = Counter()
        for g in corpus():
            result = verify(g, decide(g))
            if reference:
                want = reference["classify"](reference["eliminate"](reference["steps"](*g)))
                if result != ("none" if want == "never" else want):
                    raise ValueError((g, result, want))
            answers[result] += 1
        if answers != expected:
            raise ValueError(answers)
        stats[corpus.__name__] = dict(answers)

    if fixtures:
        fixtures.mkdir(parents=True, exist_ok=False)
    for i, (data, want) in enumerate(cases()):
        g = graph(data)
        certificate = decide(g)
        if verify(g, certificate) != want:
            raise ValueError((g, certificate, want))
        if fixtures:
            target = fixtures / f"Proof{i:02}"
            target.with_suffix(".json").write_text(json.dumps(data))
            evidence = target.with_suffix(".cert")
            evidence.write_text(encode(certificate))
            target.with_suffix(".lean").write_text(lean(data, read_cert(evidence)))
    stats["fixtures"] = len(cases())
    stats["rejected"] = corrupt()
    stats["doubling"] = []
    for k in (1, 8, 32, 128, 512):
        g, h = graph(doubling(k, False)), graph(doubling(k, True))
        yes, no = decide(g), decide(h)
        if verify(g, yes) != "zero" or verify(h, no) != "none":
            raise ValueError(k)
        width = max(abs(row[1]).bit_length() for row in yes["rows"])
        facts = replay(h, no["proof"])
        if width < k or max(abs(w) for _, w, _, _ in facts) < 2**(k-1):
            raise ValueError("missing forced shift")
        stats["doubling"].append({"k": k, "offset_bits": width, "proof_lines": len(facts)})
    return stats


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--reference", type=Path, help="compare.py at #305, checked by hash")
    cli.add_argument("--fixtures", type=Path, help="write inputs, evidence and Lean tests to a new directory")
    args = cli.parse_args()
    ref = None
    if args.reference:
        if hashlib.sha256(args.reference.read_bytes()).hexdigest() != REFERENCE:
            cli.error("wrong #305 reference source")
        ref = runpy.run_path(str(args.reference))
    stats = run(ref, args.fixtures)
    print(json.dumps({"status": "PASS", "summary": "walk certificates checked",
                      "reference": REFERENCE if ref else "NOT_RUN", **stats}, sort_keys=True))
