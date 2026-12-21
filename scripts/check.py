"""Rebuilds every graph from its generators and measures it. Standard library only.

usage: python scripts/check.py [--edges]    --edges also writes edge lists next to the graphs
"""
import re
import sys
from pathlib import Path


def mul(p, q):
    return tuple(q[i] for i in p)


for path in sorted((Path(__file__).parent.parent / "graphs").glob("d*_n*[0-9].txt")):
    degree, order = map(int, re.match(r"d(\d+)_n(\d+)$", path.stem).groups())
    gens = [tuple(map(int, l.split())) for l in path.read_text().splitlines() if l and l[0] != "#"]
    one = tuple(range(len(gens[0])))
    assert all(sorted(s) == list(one) for s in gens), "not a permutation"
    assert len(set(gens)) == degree and one not in gens
    inverses = {tuple(sorted(one, key=lambda i: s[i])) for s in gens}
    assert inverses == set(gens), "not closed under inverses"

    # the graph looks the same from every vertex, so one search from the identity is enough
    index, layer, layers = {one: 0}, [one], [1]
    while layer:
        nxt = []
        for g in layer:
            for s in gens:
                h = mul(g, s)
                if h not in index:
                    index[h] = len(index)
                    nxt.append(h)
        layer = nxt
        if layer:
            layers.append(len(layer))
    assert len(index) == order and len(layers) == 4
    print(f"degree {degree}: {order} vertices, diameter {len(layers) - 1}, vertices by distance {layers}")

    if "--edges" in sys.argv:
        edges = sorted({tuple(sorted((index[g], index[mul(g, s)]))) for g in index for s in gens})
        path.with_suffix(".edges").write_text("".join(f"{u} {v}\n" for u, v in edges))
