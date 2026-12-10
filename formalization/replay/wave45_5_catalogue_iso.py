#!/usr/bin/env python3
"""Check a row bijection up to simple-graph isomorphism between two catalogues.

Usage: python3 wave45_5_catalogue_iso.py BUNDLED.g6 GENERATED.g6
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Graph:
    neighbors: tuple[frozenset[int], ...]
    edges: frozenset[tuple[int, int]]

    @property
    def order(self) -> int:
        return len(self.neighbors)


def decode(row: bytes) -> Graph:
    if not row or any(not 63 <= byte <= 126 for byte in row):
        raise ValueError("invalid graph6 byte")
    order = row[0] - 63
    bit_count = order * (order - 1) // 2
    if not 5 <= order <= 12 or len(row) != 1 + (bit_count + 5) // 6:
        raise ValueError("unexpected order or graph6 payload length")

    neighbors = [set() for _ in range(order)]
    edges = set()
    for b in range(1, order):
        for a in range(b):
            i = b * (b - 1) // 2 + a
            if (row[1 + i // 6] - 63) & (1 << (5 - i % 6)):
                edges.add((a, b))
                neighbors[a].add(b)
                neighbors[b].add(a)
    if len(edges) != 3 * order - 6:
        raise ValueError("unexpected edge count")
    return Graph(tuple(map(frozenset, neighbors)), frozenset(edges))


def load(path: Path) -> list[Graph]:
    rows = path.read_bytes().split(b"\n")
    if rows[-1] == b"":
        rows.pop()
    graphs = []
    for line, row in enumerate(rows, 1):
        try:
            graphs.append(decode(row))
        except ValueError as exc:
            raise SystemExit(f"{path}:{line}: {exc}") from exc
    counts = Counter(graph.order for graph in graphs)
    expected = dict(enumerate((1, 2, 5, 14, 50, 233, 1249, 7595), 5))
    if counts != expected:
        raise SystemExit(f"{path}: unexpected counts by order: {dict(counts)}")
    return graphs


def refine(graph: Graph) -> tuple[tuple[int, ...], tuple]:
    """Canonical color classes and a cheap isomorphism-invariant fingerprint."""
    colors = (0,) * graph.order
    history = []
    while True:
        signatures = [
            (colors[v], tuple(sorted(colors[w] for w in neighbors)))
            for v, neighbors in enumerate(graph.neighbors)
        ]
        key = tuple(sorted(signatures))
        history.append(key)
        palette = {signature: i for i, signature in enumerate(sorted(set(key)))}
        next_colors = tuple(palette[signature] for signature in signatures)
        if colors == next_colors:
            return colors, tuple(history)
        colors = next_colors


def isomorphism(
    source: Graph, target: Graph, source_colors: tuple[int, ...], target_colors: tuple[int, ...]
) -> tuple[int, ...] | None:
    allowed = [
        tuple(w for w, target_color in enumerate(target_colors) if color == target_color)
        for color in source_colors
    ]
    assigned = {}
    used = set()

    def search() -> tuple[int, ...] | None:
        if len(assigned) == source.order:
            return tuple(assigned[v] for v in range(source.order))
        options = []
        for v, allowed_images in enumerate(allowed):
            if v in assigned:
                continue
            candidates = [
                w for w in allowed_images if w not in used and all(
                    (u in source.neighbors[v]) == (image in target.neighbors[w])
                    for u, image in assigned.items()
                )
            ]
            if not candidates:
                return None
            options.append((v, candidates))
        next_vertex, next_candidates = min(options, key=lambda option: len(option[1]))
        for image in next_candidates:
            assigned[next_vertex] = image
            used.add(image)
            relabeling = search()
            if relabeling is not None:
                return relabeling
            used.remove(image)
            del assigned[next_vertex]
        return None

    return search()


def verify(bundled: list[Graph], generated: list[Graph]) -> None:
    buckets = defaultdict(list)
    for row, graph in enumerate(bundled, 1):
        colors, fingerprint = refine(graph)
        buckets[fingerprint].append((row, graph, colors))

    matched = set()
    for row, graph in enumerate(generated, 1):
        colors, fingerprint = refine(graph)
        for literal_row, literal_graph, literal_colors in buckets[fingerprint]:
            if literal_row in matched:
                continue
            relabeling = isomorphism(graph, literal_graph, colors, literal_colors)
            if relabeling is None:
                continue
            # Every accepted result is checked by comparing literal edge sets
            # under a bijection. Refinement only guides the search.
            mapped_edges = frozenset(tuple(sorted((relabeling[a], relabeling[b])))
                                     for a, b in graph.edges)
            if sorted(relabeling) != list(range(literal_graph.order)) or mapped_edges != literal_graph.edges:
                raise SystemExit(f"invalid relabeling for generated row {row}")
            matched.add(literal_row)
            break
        else:
            raise SystemExit(f"generated row {row} has no unmatched bundled isomorphic row")
    if len(matched) != len(bundled):
        raise SystemExit("some bundled rows were unmatched")
    print(f"Checked {len(matched)} exact graph relabelings between the two catalogues.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundled", type=Path)
    parser.add_argument("generated", type=Path)
    args = parser.parse_args()
    verify(load(args.bundled), load(args.generated))


if __name__ == "__main__":
    main()
