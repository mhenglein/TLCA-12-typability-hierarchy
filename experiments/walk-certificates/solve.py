"""Produce a least-order certificate. Only the graph reader is shared with check.py."""

from collections import deque
import sys
from typing import NamedTuple

from graph import graph, load, encode


class Proof:
    """Instructions denote actual links or descents. Weights are not serialized."""

    def __init__(self):
        self.lines = []
        self.w = []

    def emit(self, weight, *instruction):
        self.w.append(weight)
        self.lines.append(list(instruction))
        return len(self.w) - 1

    def rev(self, i):
        return self.emit(-self.w[i], "rev", i)

    def join(self, i, j, *tail):
        i = self.emit(self.w[i] + self.w[j], "add", i, j)
        for k in tail:
            i = self.join(i, k)
        return i

    def times(self, i, n):
        assert n > 0
        out = i
        for digit in bin(n)[3:]:
            out = self.join(out, out)
            if digit == "1":
                out = self.join(out, i)
        return out

    def export(self, *ends):
        # Discard all instructions outside the conclusion's dependency DAG.
        used = set(ends)
        deps = {"add": 2, "rev": 1, "project": 1}
        for i in reversed(range(len(self.lines))):
            if i in used:
                line = self.lines[i]
                used.update(line[1:1 + deps.get(line[0], 0)])
        order = sorted(used)
        remap = {i: j for j, i in enumerate(order)}
        proof = []
        for i in order:
            line = self.lines[i].copy()
            for j in range(1, 1 + deps.get(line[0], 0)):
                line[j] = remap[line[j]]
            proof.append(line)
        return {"proof": proof, "ends": [remap[i] for i in ends]}


class Arc(NamedTuple):
    src: int
    dst: int
    line: int


class Quotient:
    def __init__(self, g, proof):
        self.p = p = proof
        self.parent = list(range(g.n))
        self.up = [p.emit(0, "same", x) for x in self.parent]
        size = [1] * g.n
        agenda = deque((x, y, p.emit(1, "edge", i)) for i, (x, y) in enumerate(g.asks))
        conflicts = []
        hub = {}

        def project(e, f, line):
            for side in (1, 2):
                node = p.emit(p.w[line], "project", line, e, f, side)
                agenda.append((g.forks[e][side], g.forks[f][side], node))

        for i, (x, _, _) in enumerate(g.forks):
            if x in hub:
                project(hub[x], i, self.up[x])
            else:
                hub[x] = i

        # A union retains one fork, generating exactly two obligations if
        # both components carried one. Defer all periods until classes settle.
        while agenda:
            x, y, line = agenda.popleft()
            u, a = self.find(x)
            v, b = self.find(y)
            link = p.join(p.rev(a), line, b)
            if u == v:
                if p.w[link]:
                    conflicts.append((u, link))
                continue
            if size[u] > size[v]:
                u, v, link = v, u, p.rev(link)
            self.parent[u], self.up[u] = v, link
            size[v] += size[u]
            if u in hub:
                e = hub.pop(u)
                if v in hub:
                    f = hub[v]
                    _, l = self.find(g.forks[e][0])
                    _, r = self.find(g.forks[f][0])
                    project(e, f, p.join(l, p.rev(r)))
                else:
                    hub[v] = e

        self.root, self.offset = [], []
        upward = []
        for x in range(g.n):
            u, a = self.find(x)
            self.root.append(u)
            self.offset.append(-p.w[a])
            upward.append(a)

        self.out = {u: [] for u in range(g.n) if self.root[u] == u}
        for u, e in hub.items():
            x = g.forks[e][0]
            for side in (1, 2):
                y = g.forks[e][side]
                step = p.join(p.rev(upward[x]), p.emit(0, "child", e, side), upward[y])
                self.out[u].append(Arc(u, self.root[y], step))

        self.period = {}
        pending = deque(conflicts)
        while pending:
            x, loop = pending.popleft()
            u = self.root[x]
            if u in self.period:
                continue
            self.period[u] = p.join(p.rev(upward[x]), loop, upward[x])
            if u in hub:
                e = hub[u]
                a = upward[g.forks[e][0]]
                there = p.join(a, self.period[u], p.rev(a))
                for side in (1, 2):
                    node = p.emit(p.w[there], "project", there, e, e, side)
                    pending.append((g.forks[e][side], node))

    def find(self, x):
        line = self.up[x]
        x = self.parent[x]
        while x != self.parent[x]:
            line = self.p.join(line, self.up[x])
            x = self.parent[x]
        return x, line


def components(out):
    """Iterative Kosaraju, yielding components from sources to sinks."""
    incoming = {x: [] for x in out}
    for x in out:
        for e in out[x]:
            incoming[e.dst].append(x)
    seen, finish = set(), []
    for x in out:
        stack = [(x, False)]
        while stack:
            u, leaving = stack.pop()
            if leaving:
                finish.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u, True))
                stack.extend((e.dst, False) for e in out[u])
    while finish:
        x = finish.pop()
        if x not in seen:
            continue
        todo, part = [x], set()
        while todo:
            u = todo.pop()
            if u in seen:
                seen.remove(u)
                part.add(u)
                todo.extend(incoming[u])
        yield part


def bellman(part, arcs, p, scale):
    """Return feasible potentials or a simple negative cycle, never a walk cutoff."""
    d = {x: 0 for x in part}
    paths = {x: None for x in part}
    for _ in part:
        new, witness = d.copy(), paths.copy()
        changed = None
        for e in arcs:
            cost = d[e.src] + scale * p.w[e.line] - 1
            if cost < new[e.dst]:
                new[e.dst] = cost
                witness[e.dst] = (e, paths[e.src])
                changed = e.dst
        if changed is None:
            return d, None
        d, paths = new, witness

    # The last improvement uses exactly |part| arcs. Erasing any
    # repeated-vertex segment would lose the improvement.
    trace = paths[changed]
    seen, back = {changed: 0}, []
    while trace is not None:
        e, trace = trace
        back.append(e)
        if e.src in seen:
            return None, back[seen[e.src]:][::-1]
        seen[e.src] = len(back)
    raise AssertionError("improving walk has no cycle")


def path(out, start, stop):
    queue, prev = deque([start]), {start: None}
    while stop not in prev:
        for e in out[queue.popleft()]:
            if e.dst not in prev:
                prev[e.dst] = e
                queue.append(e.dst)
    steps = []
    while stop != start:
        steps.append(prev[stop])
        stop = prev[stop].src
    return steps[::-1]


def walk(p, arcs):
    line = arcs[0].line
    for e in arcs[1:]:
        line = p.join(line, e.line)
    return line


def impossible(p, zero):
    assert p.w[zero] == 0
    return {"least": "none", **p.export(zero)}


def decide(g):
    p = Proof()
    q = Quotient(g, p)
    rank, sign, potential = {}, {}, {}
    cycles = {1: {}, -1: {}}
    for j, part in enumerate(components(q.out)):
        edges = [e for x in part for e in q.out[x] if e.dst in part]
        for x in part:
            rank[x], sign[x], potential[x] = g.n - j, 0, 0
        if not edges:
            continue
        failed = {}
        for s in (1, -1):
            h, cycle = bellman(part, edges, p, s * g.n)
            if h is not None:
                for x in part:
                    sign[x], potential[x] = s, h[x]
                continue
            root = cycle[0].src
            line = walk(p, cycle)
            if p.w[line] == 0:
                return impossible(p, line)
            if root in q.period:
                loop = q.period[root]
                if (p.w[line] > 0) == (p.w[loop] > 0):
                    loop = p.rev(loop)
                return impossible(p, p.join(p.times(line, abs(p.w[loop])),
                                            p.times(loop, abs(p.w[line]))))
            failed[-s] = (root, line)
            cycles[-s][root] = line

        if len(failed) == 2:
            x, a = failed[1]
            y, b = failed[-1]
            if x != y:
                go, back = walk(p, path(q.out, x, y)), walk(p, path(q.out, y, x))
                copies = max(1, p.w[go] + p.w[back] + 1)
                b = p.join(go, p.times(b, copies), back)
            return impossible(p, p.join(p.times(a, -p.w[b]), p.times(b, p.w[a])))

    # Mark every class reachable from a cycle of each sign. The first
    # conflicting cycle gives two genuine returns with a one-way path.
    mask = dict.fromkeys(q.out, 0)
    conflict = None
    for s in (1, -1):
        bit = 1 if s == 1 else 2
        queue = deque((x, x) for x in cycles[s])
        while queue:
            x, y = queue.popleft()
            if mask[y] & bit:
                continue
            mask[y] |= bit
            if y in cycles[-s]:
                conflict = (cycles[s][x], walk(p, path(q.out, x, y)), cycles[-s][y])
                break
            queue.extend((x, e.dst) for e in q.out[y])
        if conflict:
            break
    rows = [[x, offset, int(x in q.period), rank[x], sign[x], potential[x], mask[x]]
            for x, offset in zip(q.root, q.offset, strict=True)]
    if conflict:
        return {"least": "one", "rows": rows, **p.export(*conflict)}
    return {"least": "zero", "rows": rows}


if __name__ == "__main__":
    print(encode(decide(graph(load(sys.argv[1])))))
