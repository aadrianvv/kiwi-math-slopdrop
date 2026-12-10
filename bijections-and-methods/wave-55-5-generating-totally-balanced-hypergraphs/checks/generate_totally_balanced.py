#!/usr/bin/env python3
"""Stream totally balanced simple hypergraphs as JSONL (Python standard library)."""
import argparse
import itertools
import json
from pathlib import Path


def chains(edges):
    """Produce strict inclusion chains, including the empty chain."""
    edges = sorted(edges, key=lambda a: (a.bit_count(), a))

    def visit(chain, i):
        yield chain
        for j in range(i, len(edges)):
            e = edges[j]
            if not chain or chain[-1] & e == chain[-1]:
                yield from visit(chain + (e,), j + 1)

    yield from visit((), 0)


def nest(edges, bit):
    incident = sorted((e for e in edges if e & bit), key=int.bit_count)
    return all(a & b == a for a, b in zip(incident, incident[1:]))


def lifts(edges, chain, v):
    bit = 1 << v
    def insert_bit(e):
        low = e & (bit - 1)
        return low | ((e ^ low) << 1)
    lifted = {insert_bit(e) | bit for e in chain}
    plain = {insert_bit(e) for e in edges if e not in chain}
    optional = [insert_bit(e) for e in chain if e]
    for keep in itertools.product((False, True), repeat=len(optional)):
        yield frozenset(plain | lifted | {e for e, k in zip(optional, keep) if k})


def generate(n):
    """Each labeled hypergraph as a set of nonzero edge bitmasks, once."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    if n == 0:
        yield frozenset()
        return
    for smaller in generate(n - 1):
        for chain in chains(smaller | {0}):
            for v in range(n):
                for H in lifts(smaller, chain, v):
                    if not any(nest(H, 1 << w) for w in range(v)):
                        yield H


def normalized_label(H, n):
    """Canonical edge list; factorial overhead for the optional small-n mode."""
    def relabel(p):
        return tuple(sorted(sum(1 << p[i] for i in range(n) if e & (1 << i)) for e in H))
    return min(map(relabel, itertools.permutations(range(n))))


def edge_lists(H, n):
    return [[i+1 for i in range(n) if e & (1 << i)] for e in sorted(H)]


def to_svg(n, H):
    edges = edge_lists(H, n)
    height = 50 + 34*max(1, n, len(edges))
    lines = [f'<svg xmlns="http://www.w3.org/2000/svg" width="430" height="{height}" viewBox="0 0 430 {height}">',
             '<rect width="100%" height="100%" fill="white"/>',
             '<g font-family="sans-serif" font-size="12">',
             '<text x="18" y="20">Vertices</text><text x="330" y="20">Hyperedges</text>']
    for j,e in enumerate(edges):
        for i in e:
            lines.append(f'<line x1="75" y1="{20+34*i}" x2="340" y2="{54+34*j}" stroke="#888"/>')
    for i in range(n):
        y=54+34*i
        lines.append(f'<circle cx="75" cy="{y}" r="5" fill="#287db2"/><text x="20" y="{y+4}">{i+1}</text>')
    for j in range(len(edges)):
        y=54+34*j
        lines.append(f'<rect x="335" y="{y-5}" width="10" height="10" fill="#c85a30"/><text x="360" y="{y+4}">E{j+1}</text>')
    return '\n'.join(lines+['</g></svg>'])+'\n'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("--unlabeled", action="store_true", help="one per isomorphism class (expensive)")
    p.add_argument("--limit", type=int, help="stop after this many outputs")
    p.add_argument("--svg-directory", type=Path, help="also save one incidence diagram per output")
    a=p.parse_args()
    if a.n < 0 or a.limit is not None and a.limit < 0:
        p.error("n and --limit must be nonnegative")
    base=generate(a.n)
    if a.unlabeled:
        base=(h for h in base if tuple(sorted(h)) == normalized_label(h, a.n))
    if a.svg_directory:
        a.svg_directory.mkdir(parents=True, exist_ok=True)
    for k,H in enumerate(itertools.islice(base, a.limit), 1):
        print(json.dumps(edge_lists(H,a.n)),flush=True)
        if a.svg_directory:
            (a.svg_directory / f"hypergraph-{k:06d}.svg").write_text(to_svg(a.n,H))


if __name__ == "__main__":
    main()
