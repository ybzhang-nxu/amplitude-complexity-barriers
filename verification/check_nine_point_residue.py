"""Compare the nine-point factorized residues with full-color CSW and gravity KLT.

Both calculations use the same spinors and two reference choices. The gluon
calculation glues cyclic color traces and the gravity calculation contracts
ordered CSW amplitudes against the momentum kernel.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import prod

NEGATIVE = frozenset((1, 2, 3))


@dataclass(frozen=True)
class Leg:
    """Spinors lambda=(1,x) and lambda_tilde=(q,t)."""

    x: Fraction
    q: Fraction
    t: Fraction


def coordinates(weights, offset, spacing, *, target_weight=1):
    """Weights include the heavy leg. The offset varies the specified target."""
    n = len(weights) + 4
    target = Fraction(target_weight) + offset
    soft = {i: Leg(5 + (i - 3) * spacing, Fraction(0), -Fraction(weight))
            for i, weight in enumerate(weights, 4)}
    moment = sum(-leg.t * leg.x for leg in soft.values())
    balance = 7 * (sum(weights) - target)
    legs = {1: Leg(Fraction(-1), Fraction(-1, 2), target / 2),
            2: Leg(Fraction(-7), Fraction(1, 14), (balance - moment) / 14),
            3: Leg(Fraction(1), Fraction(1, 2), target / 2),
            n: Leg(Fraction(7), Fraction(-1, 14), (balance + moment) / 14), **soft}
    columns = momentum_columns(legs, legs.keys())
    assert columns == ((0, 0), (0, 0))
    return legs


def momentum_columns(legs, labels):
    group = [legs[i] for i in labels]
    return ((sum(leg.q for leg in group), sum(leg.x * leg.q for leg in group)),
            (sum(leg.t for leg in group), sum(leg.x * leg.t for leg in group)))


def bracket(a, b):
    return a[0] * b[1] - a[1] * b[0]


def rational_mod(value, modulus):
    """Reduce a rational whose denominator is a unit modulo modulus."""
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def mhv_vertex(cycle, negative, angles, modulus):
    first, second = negative
    angle = bracket(angles[first], angles[second])
    square = angle * angle
    denominator = prod(bracket(angles[i], angles[j])
                       for i, j in zip(cycle, cycle[1:] + cycle[:1]))
    return square * square * pow(denominator, -1, modulus) % modulus


def ordered_color_matrix(order):
    """Multiply E at label 1, F at label 2 and H elsewhere on the right."""
    a, b, c, d = 1, 0, 0, 1
    for label in order:
        if label == 1:
            a, b, c, d = 0, a, 0, c
        elif label == 2:
            a, b, c, d = b, 0, d, 0
        else:
            b, d = -b, -d
    return a, b, c, d


def ordered_vertex_sum(side, negative, angles, modulus):
    current = [0, 0, 0, 0]
    for order in permutations(side):
        value = mhv_vertex(order + (0,), negative, angles, modulus)
        for j, entry in enumerate(ordered_color_matrix(order)):
            current[j] += value * entry
    return [value % modulus for value in current]


def full_color_csw(legs, reference, prime):
    """Return p times the full trace sum at offset p, modulo p²."""
    modulus = prime ** 2
    external = {i: (1, rational_mod(leg.x, modulus)) for i, leg in legs.items()}
    negative = {1, 2, 3}
    total = 0
    for size in range(2, len(legs) - 1):
        for left in combinations(sorted(legs), size):
            left_negative = negative.intersection(left)
            if len(left_negative) != 2:
                continue
            right = sorted(legs.keys() - set(left))
            right_negative = (negative - left_negative) | {0}
            col1, col2 = momentum_columns(legs, left)
            internal = tuple(rational_mod(reference * a + b, modulus)
                             for a, b in zip(col1, col2))
            angles = {**external, 0: internal}
            a, b, c, d = ordered_vertex_sum(left, left_negative, angles, modulus)
            e, f, g, h = ordered_vertex_sum(right, right_negative, angles, modulus)
            # Cutting each planar cyclic CSW graph gives two linearly ordered
            # lists. Gluing them restores the single trace of their product.
            trace = a * e + b * g + c * f + d * h
            total += trace * rational_mod(prime / bracket(col1, col2), modulus)
    return total % modulus


def verify_gluon_residue(legs, prime):
    # The two subsets of weight 40 are {4,7} and {5,6}.
    soft = range(4, 9)
    common = Fraction(16, 7) * prod(2 / (legs[i].x + 7) for i in soft)
    y = {i: -(legs[i].x + 7) / (legs[i].x + 1) for i in soft}
    permanent = y[4] * y[7] + y[5] * y[6]
    expected = rational_mod(common * permanent, prime)
    first = full_color_csw(legs, 11, prime)
    second = full_color_csw(legs, 31, prime)
    assert expected == 84802
    assert first == second and first % prime == expected
    print(f"n=9, fixed SU(2) NMHV residue modulo {prime}: {expected} (both references)")


def scaled_klt(legs, reference, prime):
    """Return p² M(e=p) modulo p². Each CSW partial is scaled by p."""
    n = len(legs)
    modulus = prime**2
    external = {i: (1, rational_mod(leg.x, modulus)) for i, leg in legs.items()}

    @lru_cache(maxsize=None)
    def propagator(subset):
        u, v = momentum_columns(legs, subset)
        internal = tuple(rational_mod(reference * a + b, modulus) for a, b in zip(u, v))
        return bracket(u, v), internal

    @lru_cache(maxsize=None)
    def scaled_inverse(subset):
        # Cancel a matched p/(-p) as a rational before reducing modulo p².
        return rational_mod(prime / propagator(subset)[0], modulus)

    def csw(order):
        total = 0
        for start in range(n):
            rotated = order[start:] + order[:start]
            for size in range(2, n - 1):
                left, right = rotated[:size], rotated[size:]
                negative_left = NEGATIVE.intersection(left)
                if len(negative_left) == 2:
                    subset = frozenset(left)
                    angles = {**external, 0: propagator(subset)[1]}
                    term_l = mhv_vertex(left + (0,), negative_left, angles, modulus)
                    term_r = mhv_vertex(right + (0,), (NEGATIVE & set(right)) | {0}, angles, modulus)
                    total += term_l * term_r * scaled_inverse(subset)
        return total % modulus

    orders = tuple(permutations(range(2, n - 1)))
    left = {a: csw((1,) + a + (n - 1, n)) for a in orders}
    right = {a: csw((1,) + a + (n, n - 1)) for a in orders}

    @lru_cache(maxsize=None)
    def kernel_factor(i, preceding):
        value = sum(propagator(frozenset((j, i)))[0] for j in preceding)
        return rational_mod(value, modulus)

    before = {a: {i: frozenset((1,) + a[:j]) for j, i in enumerate(a)} for a in orders}

    def kernel(a, b):
        return prod(kernel_factor(i, before[a][i] & before[b][i]) for i in a)

    total = sum(left[a] * sum(right[b] * kernel(a, b) for b in orders) for a in orders)
    return (-1)**n * total % modulus


def verify_gravity_residue(legs, weights, prime):
    common = Fraction(16, 49)
    ratios = {}
    for i, weight in enumerate(weights, 4):
        square = legs[i].x**2
        ratios[i] = (49-square)/(square-1)
        common *= weight/(49-square)
    matches = ratios[4]*ratios[7] + ratios[5]*ratios[6]
    expected = rational_mod(common * matches, prime)
    assert expected == 952661
    for reference in (11, 31):
        assert scaled_klt(legs, reference, prime) == prime * expected
    print(f"n=9: gravitational residue modulo {prime} = {expected} (both references)")


if __name__ == "__main__":
    prime = 1000003
    weights = [10, 28, 12, 30, 410]
    legs = coordinates(weights, prime, Fraction(1, 2**20), target_weight=40)
    verify_gluon_residue(legs, prime)
    verify_gravity_residue(legs, weights, prime)
