"""Render one verified JSON certificate as a Lean theorem about the literal input."""

import sys

from check import verify
from graph import graph, load, read_cert


def flag(b):
    return "true" if b else "false"


def row(data):
    c, p, loose, rank, sign, h, mask = data
    return (f"⟨⟨{c},{flag(loose)},{rank},{flag(sign > 0)},{hex(h)},"
            f"{flag(mask & 1)},{flag(mask & 2)}⟩,{hex(p)}⟩")


def lean(data, cert):
    g = graph(data)
    result = verify(g, cert)
    answer = {"zero": "True", "one": "0 < r", "none": "False"}[result]
    header = ["import TLCA12.WalkCertForms", "open TLCA12.Offset.Pattern",
              "open TLCA12.Offset.Pattern.WalkCert", "set_option maxRecDepth 4096",
              "set_option maxHeartbeats 2000000"]
    tests = []
    if "patterns" in data:
        # The Lean compiler retains duplicate subexpressions, in preorder.
        # Match every Python vertex and fork to its first occurrence.
        nodes, children = [], []
        forks = {x: (a, b) for x, a, b in g.forks}

        def form(s, x):
            nodes.append(x)
            if type(s) is str:
                s.encode("utf-8")
                chars = ",".join(str(ord(c)) for c in s)
                return f"(.hole (String.ofList (List.map Char.ofNat [{chars}])))"
            children.append(x)
            a, b = forks[x]
            return f"(.arr {form(s[0], a)} {form(s[1], b)})"

        pairs = [(form(l, x), form(r, y)) for (l, r), (x, y) in zip(data["patterns"], g.asks, strict=True)]
        ps = ",".join(f"({a},{b})" for a, b in pairs)
        header += ["deriving instance DecidableEq for Form",
                   f"def ps : Pairs String := [{ps}]"]
        vertex, instance = "ps.Vertex", "(compile ps)"
        ix = "ps.nodes.idxOf v.val"
        same = [f"(ps.nodes.attach[{nodes.index(x)}]'(by decide))" for x in range(g.n)]
        fork = [children.index(x) for x, _, _ in g.forks]
        tests.append(f"theorem result (r : Nat) : ps.Solvable r ↔ {answer} := patterns ok r")
        if pairs:
            a, b = pairs[0]
            tests.append(f"theorem variableResult (r : Nat) : "
                         f"Pairs.Test (Pairs.spine Prod.fst {a} ps) "
                         f"(Pairs.spine Prod.snd {b} ps) r ↔ {answer} := "
                         f"collected (a := {a}) (b := {b}) List.mem_cons_self ok r")
            if len(pairs) == 1:
                tests.append(f"theorem singleResult (r : Nat) : "
                             f"Pairs.Test (X := String) {a} {b} r ↔ {answer} := single _ _ ok r")
    else:
        vertex, instance = f"(Fin {g.n})", "input"
        ix = "v.val"
        header.append(f"def input : Input {vertex} := ⟨{g.forks},{g.asks}⟩")
        nodes, same, fork = range(g.n), range(g.n), range(len(g.forks))
        tests.append(f"theorem result (r : Nat) : input.graph.Solution r ↔ {answer} := checked ok r")

    def line(instruction):
        match instruction:
            case ["same", x]:
                return f".same {same[x]}"
            case ["child", e, side]:
                return f".child {fork[e]} {flag(side == 2)}"
            case ["project", i, e, f, side]:
                return f".project {i} {fork[e]} {fork[f]} {flag(side == 2)}"
            case _:
                return "." + " ".join(map(str, instruction))

    if "rows" in cert:
        rows = ",\n  ".join(row(cert["rows"][x]) for x in nodes)
        header += [f"def table : List Row := [{rows}]",
                   f"def rows (v : {vertex}) := table[{ix}]?.getD "
                   "⟨⟨0,false,0,false,0,false,false⟩,0⟩"]
    if "proof" in cert:
        ops = ",\n  ".join(line(o) for o in cert["proof"])
        header.append(f"def ops : List (Op {vertex}) := [{ops}]")
    term = {"zero": ".zero rows", "one": ".one rows ops", "none": ".impossible ops"}[result]
    term += "".join(f" {i}" for i in cert.get("ends", []))
    header += [f"def evidence : Evidence {vertex} := {term}",
               f"theorem ok : check {instance} {g.n} evidence = true := by decide +kernel"]
    return "\n".join(header + tests) + "\n"


if __name__ == "__main__":
    print(lean(load(sys.argv[1]), read_cert(sys.argv[2])), end="")
