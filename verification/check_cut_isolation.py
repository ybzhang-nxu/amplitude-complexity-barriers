"""Enumerate the unordered cuts on the six- and seven-point spinor slices."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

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


def verify_cuts(weights, expected_counts, expected_smallest):
    legs = coordinates(weights, 0, Fraction(1, 4096))
    n = len(legs)
    counts = [0, 0, 0]  # all cuts, cuts supported on weighted legs, matching cuts
    nonzero = []
    for size in range(2, n - 1):
        for group in combinations(range(1, n), size):
            side = set(group)
            cut = bracket(*momentum_columns(legs, side))
            assert cut == bracket(*momentum_columns(legs, legs.keys() - side))
            counts[0] += 1
            hard = NEGATIVE & side
            matched = hard == {1, 3} and sum(weights[i-4] for i in side - hard) == 1
            assert (cut == 0) == (not hard or matched)
            if not hard:
                counts[1] += 1
            elif matched:
                counts[2] += 1
            else:
                nonzero.append(abs(cut))
    assert tuple(counts) == expected_counts and min(nonzero) == expected_smallest
    print(f"n={n}: cuts={counts[0]}, pure weighted zeros={counts[1]}, "
          f"matching cuts={counts[2]}, min nonzero |s_I|={min(nonzero)}")


if __name__ == "__main__":
    verify_cuts([1, 20], (25, 1, 1), Fraction(8191, 57344))
    verify_cuts([1, 1, 20], (56, 4, 2), Fraction(585, 4096))
