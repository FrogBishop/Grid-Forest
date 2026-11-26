"""Verify the strip results or print an optimal set of grid points.

Uses only the Python standard library. All side lengths count vertices.
"""

import argparse
import hashlib
import itertools
import json
from functools import lru_cache
from pathlib import Path


def canonical(labels):
    """Number nonempty components by first appearance in the boundary."""
    numbers = {0: 0}
    result = []
    for label in labels:
        if label not in numbers:
            numbers[label] = len(numbers)
        result.append(numbers[label])
    return tuple(result)


def layers(width, height, with_witness=False):
    """Yield the full score table after each layer, starting at layer one."""
    area = width * height

    @lru_cache(maxsize=None)
    def choices(state, slot):
        # The old occupant of slot is the neighbor in the preceding layer.
        neighbors = [state[slot]]
        if slot % width:
            neighbors.append(state[slot - 1])
        if slot >= width:
            neighbors.append(state[slot - width])
        neighbors = [label for label in neighbors if label]
        joined = set(neighbors)

        boundary = list(state)
        boundary[slot] = 0
        skip = (canonical(boundary), 0)
        if len(joined) != len(neighbors):
            return (skip,)

        label = min(joined) if joined else max(state) + 1
        boundary = [label if old in joined else old for old in boundary]
        boundary[slot] = label
        return (skip, (canonical(boundary), 1))

    # For witness requests, the second value stores the decisions in scan order.
    scores = {(0,) * area: (0, 0)}
    try:
        while True:
            for slot in range(area):
                following = {}
                for state, (score, bits) in scores.items():
                    for target, keep in choices(state, slot):
                        value = score + keep
                        if target not in following or value > following[target][0]:
                            path = (bits << 1) | keep if with_witness else 0
                            following[target] = (value, path)
                scores = following
            yield scores
    finally:
        choices.cache_clear()


def fingerprint(scores):
    """SHA-256 of the lexicographically sorted state/score records."""
    digest = hashlib.sha256()
    for state, score in sorted(scores.items()):
        labels = ",".join(map(str, state))
        digest.update(f"{labels}={score}\n".encode("ascii"))
    return digest.hexdigest()


def claimed_value(section, length):
    if section == (8, 1):
        return (17 * length + 4) // 3 + int(length in (1, 5))
    if section == (10, 1):
        return {1: 10, 2: 15}.get(length, 7 * length + 2)
    if section == (3, 3):
        initial = (7, 12, 18, 24, 30, 35, 41, 47, 53, 59)
        periods, residue = divmod(length - 1, 10)
        return 58 * periods + initial[residue]
    if section == (3, 4):
        return (23 * length + 4) // 3
    raise ValueError(f"Unknown certified cross-section {section}")


def verify_certificate(record):
    section = tuple(record["cross_section"])
    start = record["start"]
    stop = start + record["period"]
    gain = record["gain"]
    reference = None
    maxima = []
    stream = layers(*section)
    try:
        for length, table in enumerate(itertools.islice(stream, stop), 1):
            best = max(value for value, _ in table.values())
            maxima.append(best)
            if best != claimed_value(section, length):
                raise ValueError(f"Incorrect claimed value at {section}, length {length}")
            if length == start:
                reference = {state: value for state, (value, _) in table.items()}
        final = {state: value for state, (value, _) in table.items()}
    finally:
        stream.close()
    if maxima != record["maxima"]:
        raise ValueError(f"Initial values differ for {section}")
    if len(reference) != record["states"] or reference.keys() != final.keys():
        raise ValueError(f"Reachable states differ for {section}")
    if any(final[state] != score + gain for state, score in reference.items()):
        raise ValueError(f"Full-vector translation fails for {section}")
    actual_hash = fingerprint(reference)
    if actual_hash != record["start_vector_sha256"]:
        raise ValueError(f"Reference fingerprint differs for {section}: {actual_hash}")
    print(f"{section[0]} x {section[1]}: {len(reference):,} states; "
          f"D[{stop}] = D[{start}] + {gain}")


def four_columns(sides, axes):
    """Construct the optimal forest on a permuted 4 x 4 x (2t) box."""
    centers = {(0, 1), (1, 3), (2, 0), (3, 2)}
    for point in itertools.product(*(range(side) for side in sides)):
        if (point[axes[0]], point[axes[1]]) in centers or sum(point) % 2 == 0:
            yield point


def optimal_points(sides):
    if len(sides) == 3 and sides.count(4) >= 2:
        axes = [axis for axis, side in enumerate(sides) if side == 4][:2]
        other = next(axis for axis in range(3) if axis not in axes)
        if sides[other] % 2 == 0:
            return list(four_columns(sides, axes))

    axes = sorted(range(len(sides)), key=sides.__getitem__)
    width = sides[axes[0]]
    height = sides[axes[1]] if len(sides) == 3 else 1
    depth = sides[axes[-1]]
    stream = layers(width, height, with_witness=True)
    try:
        table = next(itertools.islice(stream, depth - 1, depth))
        score, bits = max(table.values(), key=lambda pair: pair[0])
    finally:
        stream.close()

    points = []
    volume = width * height * depth
    for index, keep in enumerate(format(bits, f"0{volume}b")):
        if keep == "1":
            point = [0] * len(sides)
            point[axes[0]] = index % width
            if len(sides) == 3:
                point[axes[1]] = (index // width) % height
            point[axes[-1]] = index // (width * height)
            points.append(tuple(point))
    if len(points) != score:
        raise ValueError("Witness length differs from the optimal score")
    return points


def check_forest(sides, points):
    """Check coordinate bounds and every unit edge using union-find."""
    parent = {point: point for point in points}
    if len(parent) != len(points):
        raise ValueError("Duplicate point in witness")

    def root(node):
        while node != parent[node]:
            parent[node] = parent[parent[node]]
            node = parent[node]
        return node

    for point in points:
        if any(not 0 <= value < side for value, side in zip(point, sides)):
            raise ValueError("Point outside the box")
        for axis in range(len(sides)):
            neighbor = list(point)
            neighbor[axis] += 1
            neighbor = tuple(neighbor)
            if neighbor in parent:
                first, second = root(point), root(neighbor)
                if first == second:
                    raise ValueError("Cycle in induced witness")
                parent[first] = second


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", nargs="+", type=int, metavar="SIDE",
                        help="print a maximum forest for two or three positive side lengths")
    args = parser.parse_args()
    if args.witness is not None:
        sides = tuple(args.witness)
        if len(sides) not in (2, 3) or min(sides) < 1:
            parser.error("--witness requires two or three positive side lengths")
        points = optimal_points(sides)
        check_forest(sides, points)
        print(len(points))
        for point in points:
            print(*point)
        return

    path = Path(__file__).with_name("certificates.json")
    for record in json.loads(path.read_text(encoding="utf-8")):
        verify_certificate(record)
    print("All four full-vector identities and all listed initial values hold.")


if __name__ == "__main__":
    main()
