#!/usr/bin/env python3
"""Regenerate the two Lean strict-sign certificates from the bundled traces."""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import sys
from unittest.mock import patch


FORMALIZATION = Path(__file__).resolve().parents[1]
CHECKS = (
    FORMALIZATION.parent
    / "results"
    / "posets-and-topology"
    / "wave-14-4-lambda-sphere-nonpolytopality"
    / "checks"
)

sys.dont_write_bytecode = True
sys.path.insert(0, str(CHECKS))
import search_lambda_signs as search


def labels(vertices):
    return "[" + ", ".join(map(str, vertices)) + "]"


def integer(value):
    return f"({value})" if value < 0 else str(value)


def bracket_key(facet, vertex):
    return tuple(sorted((*facet, vertex)))


def bracket(vertices):
    return f"(B {labels(vertices)})"


def relation(sign, left, right):
    boolean = "true" if sign == 1 else "false"
    return f"Rel {boolean} {bracket(left)} {bracket(right)}"


def signed(sign, expression):
    return expression if sign == 1 else f"(-{expression})"


class Derivation:
    """Track signed bracket relations and the Lean facts that justify them.

    A graph edge records whether two canonical bracket signs agree. The reverse
    direction uses the same sign and applies Lean's `rel_symm` to the proof.
    Breadth-first search selects a path, whose edges are composed in order with
    `rel_chain`. Even a path used only to test connectivity records its proof
    steps, since those steps affect the numbering of later facts.
    """

    def __init__(self):
        self.lines = {}
        self.parents = {}
        self.graph = defaultdict(list)

    def add(self, line, dependencies=()):
        name = f"h{len(self.lines)}"
        self.lines[name] = line.replace("@", name)
        self.parents[name] = dependencies
        return name

    def link(self, left, right, sign, line, dependencies=()):
        proof = self.add(line, dependencies)
        self.graph[left].append((right, sign, proof, False))
        self.graph[right].append((left, sign, proof, True))

    def path(self, start, end):
        if start == end:
            # An incident strict relation proves the bracket itself is nonzero.
            _, _, proof, reverse = self.graph[start][0]
            if reverse:
                line = f"have @ := rel_chain (rel_symm {proof}) {proof}"
            else:
                line = f"have @ := rel_chain {proof} (rel_symm {proof})"
            return 1, self.add(line, [proof])

        queue = deque([start])
        predecessors = {start: None}
        while queue and end not in predecessors:
            vertex = queue.popleft()
            for neighbor, sign, proof, reverse in self.graph[vertex]:
                if neighbor not in predecessors:
                    predecessors[neighbor] = (vertex, sign, proof, reverse)
                    queue.append(neighbor)
        if end not in predecessors:
            return 0, None

        edges = []
        sign = 1
        vertex = end
        while vertex != start:
            vertex, edge_sign, proof, reverse = predecessors[vertex]
            sign *= edge_sign
            edges.append((proof, reverse))

        path_proof = None
        for proof, reverse in reversed(edges):
            if reverse:
                proof = self.add(f"have @ := rel_symm {proof}", [proof])
            if path_proof is not None:
                proof = self.add(
                    f"have @ := rel_chain {path_proof} {proof}", [path_proof, proof]
                )
            path_proof = proof
        return sign, path_proof

    def render(self, conclusion):
        """Emit the conclusion's dependency closure in original proof order."""
        needed = set()

        def visit(name):
            if name in needed:
                return
            needed.add(name)
            for parent in self.parents[name]:
                visit(parent)

        visit(conclusion)
        lines = (f"  {line}" for name, line in self.lines.items() if name in needed)
        return "\n".join(lines) + f"\n  exact {conclusion}\n"


def facet_relation(facet, vertex, representative):
    left = bracket_key(facet, vertex)
    right = bracket_key(facet, representative)
    sign = search.sign((*facet, vertex)) * search.sign((*facet, representative))
    return left, right, sign


def support(facet, vertex, representative):
    left, right, sign = facet_relation(facet, vertex, representative)
    return (
        f"have @ : {relation(sign, left, right)} :=\n"
        f"    checked_facet sides {labels(facet)} {integer(vertex)} "
        f"{integer(representative)} (by decide) (by decide) (by decide) (by decide +kernel)"
    )


def supporting_derivation(retained, vertices):
    derivation = Derivation()
    for facet in retained:
        representative = next(vertex for vertex in vertices if vertex not in facet)
        for vertex in vertices:
            if vertex in facet or vertex == representative:
                continue
            left, right, sign = facet_relation(facet, vertex, representative)
            if not derivation.path(left, right)[0]:
                derivation.link(left, right, sign, support(facet, vertex, representative))
    return derivation


def trace_cases(data, facets, retained, vertices):
    """Use the bundled trace and, when needed, an alternate bridge sign.

    Facet supports constrain relative signs inside each component of the
    bracket graph. With a single component the bundled trace suffices. For a
    disconnected graph, split on the sign relating the reference bracket to
    the first bracket outside its component. Generate the other trace by
    flipping the facet orientations outside the reference component and
    rerunning the bundled deterministic search.
    """
    derivation = supporting_derivation(retained, vertices)
    reference = next(iter(derivation.graph))
    other = next((key for key in derivation.graph if not derivation.path(reference, key)[0]), None)
    trace = [record for record in data["premises"] if record[0] == "relation"]
    trace.append(data["final"])
    if other is None:
        return reference, other, [(1, trace)]

    orientations = search.oriented(facets)

    def canonical_orientation(key):
        facet = next(facet for facet in retained if set(facet) < set(key))
        vertex, = set(key) - set(facet)
        return orientations[facet] * search.sign((*facet, vertex))

    bridge_sign = canonical_orientation(reference) * canonical_orientation(other)
    flipped = {}
    for facet, sign in orientations.items():
        flipped[facet] = sign
        if facet in retained:
            vertex = next(vertex for vertex in vertices if vertex not in facet)
            if not derivation.path(reference, bracket_key(facet, vertex))[0]:
                flipped[facet] = -sign

    with patch.object(search, "oriented", return_value=flipped):
        ok, _, final, premises, columns = search.certify(facets, lambda facet: facet in retained)
    assert ok and final[0] == "relation"

    alternate = [record for _, _, _, record in premises if record[0] == "relation"]
    alternate.append(final)
    alternate = [
        ("relation", [(columns[a], columns[b], sign) for a, b, sign in terms], index)
        for _, terms, index in alternate
    ]
    return reference, other, [(bridge_sign, trace), (-bridge_sign, alternate)]


def prove_trace(derivation, trace):
    """Turn each three-term step into strict-sign consequences in Lean."""
    for step, (_, terms, inferred) in enumerate(trace):
        terms = [(tuple(left), tuple(right), sign) for left, right, sign in terms]
        sets = [set(vertices) for left, right, _ in terms for vertices in (left, right)]
        common = sorted(set.intersection(*sets))
        extra = sorted(set.union(*sets) - set(common))

        used = []
        signs = []
        terminal = step == len(trace) - 1
        for index, (left, right, coefficient) in enumerate(terms):
            if index == inferred and not terminal:
                continue
            sign, proof = derivation.path(left, right)
            assert proof is not None, (step, index, left, right)
            used.append((proof, left, right, sign))
            signs.append(sign * coefficient)
        assert len(set(signs)) == 1

        left, right, coefficient = terms[inferred]
        wanted = -signs[0] * coefficient
        a, b, c, e = extra

        def raw_bracket(x, y):
            vertices = (*common, x, y)
            return signed(search.sign(vertices), bracket(sorted(vertices)))

        args = " ".join(map(integer, extra))
        pieces = [
            f"have G := gp {labels(common)} (by decide) {args} (by decide)",
            f"change {raw_bracket(a, b)} * {raw_bracket(c, e)}"
            f" - {raw_bracket(a, c)} * {raw_bracket(b, e)}"
            f" + {raw_bracket(a, e)} * {raw_bracket(b, c)} = 0 at G",
        ]
        for index, (proof, x, y, sign) in enumerate(used):
            comparison = ">" if sign == 1 else "<"
            pieces.append(f"have z{index} : {bracket(x)} * {bracket(y)} {comparison} 0 := {proof}")
        if not terminal:
            comparison = ">" if wanted == 1 else "<"
            pieces.append(f"change {bracket(left)} * {bracket(right)} {comparison} 0")
        pieces.append("linarith only [G, " + ", ".join(f"z{i}" for i in range(len(used))) + "]")

        statement = "False" if terminal else relation(wanted, left, right)
        line = f"have @ : {statement} := by\n    " + "\n    ".join(pieces)
        dependencies = [proof for proof, _, _, _ in used]
        if terminal:
            return derivation.render(derivation.add(line, dependencies))
        derivation.link(left, right, wanted, line, dependencies)
    raise ValueError("certificate trace is empty")


def render_certificate(data):
    dimension = data["dimension"]
    index = data["n"]
    facets = search.lambda_sphere(dimension, index)
    next_facets = search.lambda_sphere(dimension, index + 1)
    retained = sorted(tuple(sorted(facet)) for facet in facets & next_facets)
    vertices = sorted(set().union(*facets))
    reference, other, cases = trace_cases(data, facets, retained, vertices)

    retained_name = f"retained{dimension}"
    vertices_name = f"vertices{dimension}"
    sides = f"(sides : FacetSides B {retained_name} {vertices_name})"
    brackets = f"(B : List ℤ → ℝ) (gp : ThreeTerm {dimension} B)"
    retained_text = ",\n  ".join(labels(facet) for facet in retained)
    source = [
        "module",
        "public import KiwiLean.Wave14_4Sign",
        "import all Mathlib.Data.List.Sort",
        "import Mathlib.Tactic.Linarith",
        "",
        "@[expose] public section",
        "namespace KiwiLean.Wave14_4",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 12000",
        f"def {retained_name} : List (List ℤ) := [{retained_text}]",
        f"def {vertices_name} : List ℤ := {labels(vertices)}",
        "",
    ]
    for number, (sign, trace) in enumerate(cases):
        derivation = supporting_derivation(retained, vertices)
        bridge = ""
        if other is not None:
            derivation.link(reference, other, sign, "have @ := bridge")
            bridge = f" (bridge : {relation(sign, reference, other)})"
        source.append(
            f"private theorem certificate{dimension}Case{number} {brackets}\n"
            f"    {sides}{bridge} : False := by"
        )
        source.append(prove_trace(derivation, trace))

    source.append(f"theorem no_brackets_{dimension} {brackets}\n    {sides} : False := by")
    if other is None:
        source.append(f"  exact certificate{dimension}Case0 B gp sides")
    else:
        for key, name in [(reference, "hx"), (other, "hy")]:
            facet = next(facet for facet in retained if set(facet) < set(key))
            vertex, = set(key) - set(facet)
            source.append("  " + support(facet, vertex, vertex).replace("@", name))
        source.append("  rcases rel_cases hx hy with pos | neg")
        for sign, branch in [(1, "pos"), (-1, "neg")]:
            number = next(i for i, (case_sign, _) in enumerate(cases) if case_sign == sign)
            source.append(f"  · exact certificate{dimension}Case{number} B gp sides {branch}")
    source.extend(["", f"#print axioms no_brackets_{dimension}", "end KiwiLean.Wave14_4", ""])
    return "\n".join(source).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_false", dest="write", help="compare bytes (default)")
    mode.add_argument("--write", action="store_true", help="regenerate the Lean files")
    parser.set_defaults(write=False)
    args = parser.parse_args()

    traces = json.loads((CHECKS / "LAMBDA-CERTIFICATES.json").read_text(encoding="utf-8"))
    ok = True
    for trace in traces:
        path = FORMALIZATION / "KiwiLean" / f"Wave14_4Certificate{trace['dimension']}.lean"
        generated = render_certificate(trace)
        if args.write:
            path.write_bytes(generated)
            print(f"{path.name}: wrote {len(generated)} bytes")
        elif path.is_file() and path.read_bytes() == generated:
            print(f"{path.name}: matches ({len(generated)} bytes)")
        else:
            print(f"{path.name}: missing or differs from generated output", file=sys.stderr)
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
