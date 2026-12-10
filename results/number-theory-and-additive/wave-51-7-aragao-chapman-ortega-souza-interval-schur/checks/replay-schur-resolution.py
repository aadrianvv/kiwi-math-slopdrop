#!/usr/bin/env python3
"""Replay or stream the Wave 51.7 quarter-grid resolution certificate."""
import argparse
import io
from itertools import combinations
import lzma
from pathlib import Path
import sys

MAGIC = b"KSCHUR1\n"
COLORS = range(4)
VERTICES = range(4, 165)
ATOM_COUNT = len(COLORS) * len(VERTICES)


def atom(vertex, color):
    """Positive DIMACS literal for a vertex/color pair."""
    return 1 + 4 * (vertex - 4) + color


def clause_masks(literals):
    positive = negative = 0
    for literal in literals:
        if literal > 0:
            positive |= 1 << (literal - 1)
        else:
            negative |= 1 << (-literal - 1)
    return positive, negative


def canonical_cnf():
    """Generate all seed tags and clauses in their fixed one-based order."""
    for vertex in VERTICES:
        yield ('someColor', vertex), tuple(atom(vertex, c) for c in COLORS)
    for vertex in VERTICES:
        for c, d in combinations(COLORS, 2):
            yield ('exclusive', vertex, c, d), (-atom(vertex, c), -atom(vertex, d))
    for x in VERTICES:
        for y in range(x, 165 - x):
            for c in COLORS:
                literals = (-atom(x, c), -atom(y, c), -atom(x + y, c))
                yield ('noTriple', x, y, c), tuple(dict.fromkeys(literals))
    yield ('anchorZero',), (atom(4, 0),)
    yield ('anchorOne',), (atom(8, 1),)
    order = [v for v in VERTICES if v % 4 == 0]
    order.extend(v for v in VERTICES if v % 4 == 2)
    order.extend(v for v in VERTICES if v % 2 == 1)
    for i, vertex in enumerate(order[2:], 2):
        yield ('firstOther', i), (-atom(vertex, 3), *(atom(v, 2) for v in order[2:i]))


def read_uint(stream):
    """Read a canonical unsigned base-128 integer."""
    value = 0
    shift = 0
    while shift <= ATOM_COUNT + 6:
        byte = stream.read(1)
        if not byte:
            raise ValueError("unexpected end of certificate")
        byte = byte[0]
        value |= (byte & 127) << shift
        if byte < 128:
            if shift and byte == 0:
                raise ValueError("noncanonical integer")
            return value
        shift += 7
    raise ValueError("oversized certificate integer")


def read_parent(stream, index):
    delta = read_uint(stream)
    if not 0 < delta < index:
        raise ValueError(f"invalid parent reference at group {index}")
    return index - delta


def resolve(accumulator, other, pivot, accumulator_positive):
    left, right = (accumulator, other) if accumulator_positive else (other, accumulator)
    bit = 1 << pivot
    if not (left[0] & bit and right[1] & bit):
        raise ValueError("resolution requires complementary pivot literals")
    return (left[0] & ~bit) | right[0], left[1] | (right[1] & ~bit)


def print_event(event, mode, seed_tags, out, flat_ids, flat_next):
    if event[0] == 'base':
        _, index, source, tag, positive, negative = event
        flat_ids.append(flat_next)
        if mode == 'flat':
            print(f"base {flat_next} {positive} {negative}", file=out)
        else:
            seed = ' '.join(map(str, tag)) if seed_tags else source
            print(f"b {index} {seed} {positive} {negative}", file=out)
        return flat_next + 1
    _, index, parent, steps, weakened, clause = event
    if mode == 'flat':
        accumulator = flat_ids[parent]
        for pivot, other, flag, positive, negative in steps:
            left, right = ((accumulator, flat_ids[other]) if flag else
                           (flat_ids[other], accumulator))
            print(f"resolve {flat_next} {pivot} {left} {right} {positive} {negative}", file=out)
            accumulator = flat_next
            flat_next += 1
        if weakened:
            print(f"weaken {flat_next} {accumulator} {clause[0]} {clause[1]}", file=out)
            accumulator = flat_next
            flat_next += 1
        flat_ids.append(accumulator)
    else:
        print(f"g {index} {parent} {len(steps)} {clause[0]} {clause[1]}", file=out)
        for pivot, other, flag, _, _ in steps:
            print(f"{pivot} {other} {flag}", file=out)
        if weakened:
            print(f"w {clause[0]} {clause[1]}", file=out)
        flat_ids.append(0)
    return flat_next


def replay(path, mode='check', seed_tags=False, out=sys.stdout):
    """Validate every step and, optionally, stream grouped or flat proof records."""
    cnf = list(canonical_cnf())
    clauses = [None]
    flat_ids = [None]
    flat_next = 1
    learned = resolutions = weakenings = seed = 0

    with lzma.open(path, "rb") as raw, io.BufferedReader(raw) as stream:
        if stream.read(len(MAGIC)) != MAGIC:
            raise ValueError("wrong certificate format")
        initial_count = read_uint(stream)
        if not 0 < initial_count <= len(cnf):
            raise ValueError("invalid number of seed clauses")
        for index in range(1, initial_count + 1):
            delta = read_uint(stream)
            seed += delta
            if not delta or seed > len(cnf):
                raise ValueError("invalid seed index")
            tag, literals = cnf[seed - 1]
            positive, negative = clause_masks(literals)
            clauses.append((positive, negative))
            if mode != 'check':
                event = ('base', index, seed, tag, positive, negative)
                flat_next = print_event(event, mode, seed_tags, out, flat_ids, flat_next)

        while descriptor := read_uint(stream):
            count, weakened = divmod(descriptor, 2)
            index = len(clauses)
            start = read_parent(stream, index)
            accumulator = clauses[start]
            steps = []
            for _ in range(count):
                pivot, flag = divmod(read_uint(stream), 2)
                if pivot >= ATOM_COUNT:
                    raise ValueError("invalid pivot index")
                other = read_parent(stream, index)
                accumulator = resolve(accumulator, clauses[other], pivot, flag)
                if mode != 'check':
                    steps.append((pivot, other, flag, *accumulator))
            if weakened:
                positive, negative = read_uint(stream), read_uint(stream)
                p, n = accumulator
                if positive.bit_length() > ATOM_COUNT or negative.bit_length() > ATOM_COUNT:
                    raise ValueError("weakening literal out of range")
                if (p & positive, n & negative) != accumulator:
                    raise ValueError("weakening does not retain the preceding resolvent")
                accumulator = positive, negative
            clauses.append(accumulator)
            learned += 1
            resolutions += count
            weakenings += weakened
            if mode != 'check':
                event = ('group', index, start, steps, weakened, accumulator)
                flat_next = print_event(event, mode, seed_tags, out, flat_ids, flat_next)
        if stream.read(1):
            raise ValueError("trailing certificate data")

    if clauses[-1] != (0, 0):
        raise ValueError("terminal clause is not empty")
    return initial_count, learned, resolutions, weakenings, len(clauses) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--format', choices=['check', 'grouped', 'flat'], default='check')
    parser.add_argument('--seed-tags', action='store_true',
                        help='output semantic seed tokens instead of CNF ordinals in grouped form')
    options = parser.parse_args()
    bases, learned, resolutions, weakenings, final = replay(
        options.certificate, options.format, options.seed_tags)
    print(f"Verified {bases:,} seeds, {learned:,} learned clauses, {resolutions:,} resolutions, "
          f"{weakenings:,} weakenings. Terminal group {final:,} is the empty clause.",
          file=sys.stdout if options.format == 'check' else sys.stderr)


if __name__ == '__main__':
    main()
