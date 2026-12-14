"""Explicit graphs on range(n), or postorder compilation of arrow patterns."""

import json
from typing import NamedTuple


class Graph(NamedTuple):
    n: int
    forks: list
    asks: list


def graph(data):
    if type(data) is not dict:
        raise ValueError("expected an object")
    if data.keys() == {"patterns"}:
        names = {}
        forks = []

        def node(form):
            if type(form) is str:
                key = form
            elif type(form) is list and len(form) == 2:
                key = (node(form[0]), node(form[1]))
            else:
                raise ValueError("a pattern is a string or a pair of patterns")
            if key not in names:
                names[key] = len(names)
                if type(key) is tuple:
                    forks.append((names[key], *key))
            return names[key]

        if type(data["patterns"]) is not list:
            raise ValueError("expected a list")
        asks = []
        for pair in data["patterns"]:
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("expected a pair of patterns")
            asks.append((node(pair[0]), node(pair[1])))
        return Graph(len(names), forks, asks)

    if data.keys() != {"n", "forks", "asks"}:
        raise ValueError("expected n, forks, asks or patterns")
    n = data["n"]
    if type(n) is not int or n < 0:
        raise ValueError("bad vertex count")

    def tuples(rows, size):
        if type(rows) is not list:
            raise ValueError("expected a list")
        for row in rows:
            if type(row) is not list or len(row) != size or any(
                type(v) is not int or not 0 <= v < n for v in row
            ):
                raise ValueError("invalid graph entry")
            yield tuple(row)

    return Graph(n, list(tuples(data["forks"], 3)), list(tuples(data["asks"], 2)))


def load(path):
    def distinct(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate JSON key")
        return obj

    with open(path, encoding="utf-8") as src:
        return json.load(src, object_pairs_hook=distinct)


def read_cert(path):
    """Offsets and potentials use signed hex, independent of decimal digit limits."""
    cert = load(path)
    if type(cert) is not dict:
        raise ValueError("expected evidence object")
    for row in cert.get("rows", []):
        for i in (1, 5):
            value = int(row[i], 16)
            if hex(value) != row[i]:
                raise ValueError("noncanonical offset or potential")
            row[i] = value
    return cert


def encode(cert):
    data = cert.copy()
    if "rows" in data:
        data["rows"] = [[x, hex(p), flag, level, sign, hex(h), mask]
                        for x, p, flag, level, sign, h, mask in data["rows"]]
    return json.dumps(data, separators=(",", ":"))
