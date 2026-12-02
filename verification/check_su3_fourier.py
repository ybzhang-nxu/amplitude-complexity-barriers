"""Exact squared moduli for all 64 entries of the normalized SU(3) adjoint DFT."""

from collections import Counter
from fractions import Fraction
from math import prod


def su3_basis():
    # Integer matrices; their Frobenius norms are included in every contraction.
    roots = [{(a, b): 1} for a in range(3) for b in range(3) if a != b]
    return roots + [{(0, 0): 1, (1, 1): -1},
                    {(0, 0): 1, (1, 1): 1, (2, 2): -2}]


def fourier_overlap_squared(left, right):
    # F_ij = omega^(ij)/sqrt(3), omega^2 + omega + 1 = 0.
    # The unnormalized Hilbert-Schmidt overlap is (a + b*omega + c*omega^2)/3.
    coefficients = [0, 0, 0]
    for (i, j), left_value in left.items():
        for (r, s), right_value in right.items():
            coefficients[(i*r - j*s) % 3] += left_value * right_value
    a, b, c = coefficients
    numerator = a*a + b*b + c*c - a*b - a*c - b*c
    squared_norms = prod(sum(x*x for x in matrix.values()) for matrix in (left, right))
    return Fraction(numerator, 9*squared_norms)


def verify_adjoint_fourier():
    basis = su3_basis()
    counts = Counter()
    for i, left in enumerate(basis):
        for j, right in enumerate(basis):
            expected = (Fraction(1, 9), Fraction(1, 6), Fraction(0))[(i >= 6) + (j >= 6)]
            actual = fourier_overlap_squared(left, right)
            assert actual == expected
            counts[actual] += 1
    assert counts == {Fraction(1, 9): 36, Fraction(1, 6): 24, Fraction(0): 4}
    assert max(counts) == Fraction(1, 6)
    print("SU(3) adjoint DFT: 36 squared moduli 1/9, 24 of 1/6, four zero; max |U_ab| = 1/sqrt(6).")


if __name__ == "__main__":
    verify_adjoint_fourier()
