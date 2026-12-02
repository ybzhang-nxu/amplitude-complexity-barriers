"""Check the fixed-color MHV determinants and the order-four terminal Gram matrix.

For the terminal tensor use SU(2) structure constants f=epsilon with the
common phase and coupling stripped. DDM half ladders times Parke–Taylor
denominators give the two outer MHV tensors. The contraction sums all external
colors, including the hard and dummy colors.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import gcd, lcm, prod


def determinant(matrix):
    rows = [row.copy() for row in matrix]
    value = Fraction(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            rows[pivot], rows[i] = rows[i], rows[pivot]
            value = -value
        value *= rows[i][i]
        for j in range(i + 1, len(rows)):
            multiple = rows[j][i] / rows[i][i]
            for k in range(i + 1, len(rows)):
                rows[j][k] -= multiple * rows[i][k]
    return value


def cyclic_trace(edges, diagonals, nodes):
    n = len(nodes)
    k = len(edges)
    value = Fraction(0)
    for others in permutations(range(1, n)):
        order = (0,) + others
        if k:
            color = edges[0][0]
            weight = 1
            for label in order:
                if label < k:
                    start, end = edges[label]
                    if start != color:
                        weight = 0
                        break
                    color = end
                else:
                    weight *= diagonals[label - k][color]
            if color != edges[0][0]:
                weight = 0
        else:
            weight = sum(prod(entries) for entries in zip(*diagonals))
        if weight:
            denominator = prod(nodes[order[(i + 1) % n]] - nodes[order[i]]
                               for i in range(n))
            value += weight / denominator
    return value


def component_determinant(edges, diagonals, nodes):
    k = len(edges)
    if not k:
        return 0
    starts, ends = zip(*edges)
    colors = set(starts) | set(ends)
    if any(starts.count(c) != ends.count(c) for c in colors):
        return 0
    u = [None] * k
    v = [None] * k
    for color in colors:
        rows = [i for i, end in enumerate(ends) if end == color]
        cols = [j for j, start in enumerate(starts) if start == color]
        for i in rows:
            u[i] = (-prod(nodes[i] - nodes[j] for j in cols)
                    / prod(nodes[i] - nodes[j] for j in rows if j != i))
        for j in cols:
            v[j] = (prod(nodes[j] - nodes[i] for i in rows)
                    / prod(nodes[j] - nodes[i] for i in cols if i != j))
    matrix = [[1 / (nodes[j] - nodes[i]) if ends[i] == starts[j] else Fraction(0)
               for j in range(k)] for i in range(k)]
    assert all(sum(matrix[i][h] * u[j] * matrix[j][h] * v[h] for h in range(k))
               == int(i == j) for i in range(k) for j in range(k))
    second = [[u[i] * v[i] * matrix[i][j] ** 2 - int(i == j and i != 0)
               for j in range(k)] for i in range(k)]
    value = determinant(matrix) * determinant(second)
    for label, diagonal in enumerate(diagonals, start=k):
        value *= sum((diagonal[end] - diagonal[start]) / (nodes[label] - nodes[i])
                     for i, (start, end) in enumerate(edges))
    return value


def verify_mhv_components():
    cases = [
        ([(0, 1), (1, 0)], []),
        ([(0, 1), (0, 1), (1, 0), (1, 0)], []),
        ([(0, 1), (1, 2), (2, 0)], []),
        ([(0, 1), (1, 2), (2, 0), (0, 2), (2, 0)], [(1, -1, 0), (1, 1, -2)]),
        ([(0, 1), (1, 0), (2, 3), (3, 2)], []),
        ([(0, 1), (1, 0)] * 3, [(1, -1), (3, -3)]),
        ([(0, 1), (1, 2)], [(1, -1, 0)]),
        ([(0, 1)], [(1, -1), (2, -2)]),
        ([], [(1, -1, 0), (2, -2, 0), (1, 1, -2), (2, -1, -1)]),
    ]
    assert len(cases) == 9
    for edges, diagonals in cases:
        nodes = [Fraction((i + 2) ** 2) for i in range(len(edges) + len(diagonals))]
        expected = cyclic_trace(edges, diagonals, nodes)
        assert component_determinant(edges, diagonals, nodes) == expected
    print(f"{len(cases)} exact Cartan--Weyl component checks passed, including the balanced Cauchy inverses")


def bracket(first, second):
    """Return the color and coefficient of the SU(2) bracket."""
    if first == second:
        return 0, 0
    color = 3 - first - second
    sign = 1 if (second - first) % 3 == 1 else -1
    return color, sign


def row_tensor(size, marked_site):
    """Construct each row's map from its twin inputs to two output colors."""
    rows = []
    for inputs in product(range(3), repeat=2 * size):
        outputs = defaultdict(int)
        for orientation in (0, 1):
            left = inputs[2 * marked_site + orientation]
            layer = []
            for site in range(size):
                pair_start = 2 * site
                if site == marked_site:
                    layer.append((inputs[pair_start + 1 - orientation], 1))
                else:
                    layer.append(bracket(*inputs[pair_start : pair_start + 2]))
            while len(layer) > 1:
                merged = []
                for (a, weight_a), (b, weight_b) in zip(layer[::2], layer[1::2]):
                    color, sign = bracket(a, b)
                    merged.append((color, sign * weight_a * weight_b))
                layer = merged
            right, sign = layer[0]
            if sign:
                outputs[3 * left + right] += sign
        rows.append(outputs)
    return rows


def row_gram(first, second):
    gram = [[0] * 9 for _ in range(9)]
    for left, right in zip(first, second):
        for a, weight_a in left.items():
            for b, weight_b in right.items():
                gram[a][b] += weight_a * weight_b
    return gram


def angle(a, b):
    """Bracket of spinors (1,a),(1,b), with None denoting (0,1)."""
    if a is None:
        return -1
    if b is None:
        return 1
    return b - a


def mhv(slopes, negative):
    """Return the integer MHV numerator tensor and its common denominator."""
    size = len(slopes)
    orders = {}
    numerator = angle(slopes[negative[0]], slopes[negative[1]]) ** 4
    for middle in permutations(range(1, size - 1)):
        order = (0,) + middle + (size - 1,)
        denominator = 1
        for i, j in zip(order, order[1:] + order[:1]):
            denominator *= angle(slopes[i], slopes[j])
        orders[order] = Fraction(numerator, denominator)

    common = lcm(*(value.denominator for value in orders.values()))
    tensor = defaultdict(int)
    for order, term in orders.items():
        factor = term.numerator * (common // term.denominator)
        # Generate only nonzero color assignments of the nested half ladder.
        layer = [((color,), color, factor) for color in range(3)]
        for _ in order[1:-1]:
            following = []
            for prefix, current, weight in layer:
                for color in range(3):
                    child, sign = bracket(current, color)
                    if sign:
                        following.append((prefix + (color,), child, weight * sign))
            layer = following
        for prefix, last, weight in layer:
            colors = [0] * size
            for site, color in zip(order, prefix + (last,)):
                colors[site] = color
            tensor[tuple(colors)] += weight

    divisor = gcd(common, *tensor.values())
    reduced = {colors: value // divisor for colors, value in tensor.items() if value}
    return reduced, common // divisor


def group_row_colors(tensor, hard_count):
    """Use base-nine digits so left/right rows can be paired without a lookup."""
    groups = defaultdict(list)
    for colors, weight in tensor.items():
        hard = colors[:hard_count]
        internal = colors[-1]
        row_code = sum(color * 9**i for i, color in enumerate(colors[hard_count:-1]))
        groups[hard, internal].append((row_code, weight))
    return groups


def norm_squared(left, right, gram, size):
    left = group_row_colors(left, 2)
    right = group_row_colors(right, 3)
    nonzero = [[(b, weight) for b, weight in enumerate(row) if weight] for row in gram]
    norm = 0
    for hard_left in product(range(3), repeat=2):
        for hard_right in product(range(3), repeat=3):
            tensor = defaultdict(int)
            for internal in range(3):
                for i, weight_l in left[hard_left, internal]:
                    for j, weight_r in right[hard_right, internal]:
                        tensor[3 * i + j] += weight_l * weight_r

            # Apply one 9x9 Gram matrix per row. Its digit is the pair of
            # left and right colors after that row's final merger.
            contracted = tensor
            for row in range(size):
                step = 9**row
                following = defaultdict(int)
                for code, value in contracted.items():
                    old = (code // step) % 9
                    for new, weight in nonzero[old]:
                        following[code + (new - old) * step] += value * weight
                contracted = following
            norm += sum(value * contracted.get(code, 0) for code, value in tensor.items())
    return norm


def verify_terminal_tensor():
    size = 4
    rows = [row_tensor(size, mark) for mark in range(size)]
    gram = row_gram(rows[0], rows[0])
    for a, b in product(range(9), repeat=2):
        swapped = 3 * (a % 3) + a // 3
        assert gram[a][b] == 160 * (a == b) + 32 * (swapped == b)
    zero = [[0] * 9 for _ in range(9)]
    row_grams = {(a, b): row_gram(rows[a], rows[b]) for a, b in product(range(size), repeat=2)}
    for (a, b), result in row_grams.items():
        assert result == (gram if a == b else zero)
    print("All four diagonal row Grams equal 160 I + 32 Swap.")
    print("All twelve mixed row Grams vanish.")

    # Internal spinors have slope infinity. Include one dummy at slope 6.
    centers = [2, 3, 4, 5]
    left, den_l = mhv([-1, 1] + centers + [None], (0, 1))
    right, den_r = mhv([-7, 7, 6] + centers + [None], (0, 7))
    norm = Fraction(norm_squared(left, right, gram, size), (den_l * den_r) ** 2)
    assert norm == Fraction(303172957601750472599356352, 2139526661146875)
    diagonal_count = 0
    mixed_count = 0
    for first, second in product(permutations(range(size)), repeat=2):
        factors = [row_grams[pair] for pair in zip(first, second)]
        if first == second:
            assert all(factor == gram for factor in factors)
            diagonal_count += 1
        else:
            assert zero in factors
            mixed_count += 1
    assert (diagonal_count, mixed_count) == (24, 552)
    print(f"Each of the {diagonal_count} terminal squared norms equals {norm}.")
    print("All 552 mixed contractions vanish by the zero mixed row Grams.")


if __name__ == "__main__":
    verify_mhv_components()
    verify_terminal_tensor()
