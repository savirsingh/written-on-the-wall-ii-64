"""Compute the invariants of the published graph6 witness using only Python."""
from itertools import combinations
from math import isqrt
from pathlib import Path


def read_graph6(path):
    """Read a single graph in the one-byte-order graph6 format (n <= 62)."""
    encoded = path.read_text(encoding="ascii").strip()
    values = [ord(char) - 63 for char in encoded]
    if not values or not 0 <= values[0] <= 62 or any(not 0 <= v < 64 for v in values):
        raise ValueError("Expected a graph6 line with a one-byte order")
    n, *words = values
    size = n * (n - 1) // 2
    bits = [word >> shift & 1 for word in words for shift in range(5, -1, -1)]
    if len(words) != (size + 5) // 6 or any(bits[size:]):
        raise ValueError("Incorrect graph6 length or padding")
    neighbors = [set() for _ in range(n)]
    pairs = ((i, j) for j in range(n) for i in range(j))
    for (i, j), bit in zip(pairs, bits):
        if bit:
            neighbors[i].add(j)
            neighbors[j].add(i)
    return neighbors


def is_connected(neighbors):
    seen = {0}
    stack = [0]
    while stack:
        for vertex in neighbors[stack.pop()] - seen:
            seen.add(vertex)
            stack.append(vertex)
    return len(seen) == len(neighbors)


def is_forest(subset, neighbors):
    """Peel leaves and isolated vertices until nothing remains or a cycle survives."""
    remaining = set(subset)
    while remaining:
        leaves = {v for v in remaining if len(neighbors[v] & remaining) <= 1}
        if not leaves:
            return False
        remaining -= leaves
    return True


def main():
    path = Path(__file__).resolve().parents[1] / "data" / "witness.g6"
    neighbors = read_graph6(path)
    n = len(neighbors)
    if n != 12 or not is_connected(neighbors):
        raise SystemExit("Expected a connected graph on 12 vertices")
    alpha = forest_number = 0
    for k in range(n + 1):
        for subset in combinations(range(n), k):
            if all(v not in neighbors[u] for u, v in combinations(subset, 2)):
                alpha = k
            if is_forest(subset, neighbors):
                forest_number = k
    edges = sum(map(len, neighbors)) // 2
    delta = max(map(len, neighbors))
    radicand = alpha * (1 + n % delta)
    predicted = 1 + isqrt(radicand - 1)
    if (edges, delta, alpha, forest_number, predicted) != (39, 7, 3, 4, 5):
        raise SystemExit("The witness invariants differ from the theorem")
    print(f"Checked all {2**n:,} subsets of the {n}-vertex, {edges}-edge graph.")
    print(f"Maximum degree {delta}, independence number {alpha}, largest induced forest {forest_number}.")
    print(f"Conjecture 64 requires ceil(sqrt({radicand})) = {predicted}.")


if __name__ == "__main__":
    main()
