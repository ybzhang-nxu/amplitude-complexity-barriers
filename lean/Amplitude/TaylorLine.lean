import Mathlib

namespace Amplitude.Taylor
open Polynomial

variable {F R σ : Type*} [CommRing F] [CommRing R]

/-- The line used to eliminate division. Its coefficient ring R may already
be a polynomial ring, so the endpoint variables stay algebraically independent. -/
noncomputable def lineCoord (a x : σ → R) (i : σ) : Polynomial R :=
  C (a i) + X * C (x i-a i)

noncomputable def alongLine (φ : F →+* R) (a x : σ → R) (p : MvPolynomial σ F) :
    Polynomial R :=
  p.eval₂ (C.comp φ) (lineCoord a x)

theorem line_degree (a x : σ → R) (i : σ) : (lineCoord a x i).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_mul_le).trans (by simpa using (Polynomial.natDegree_X_le : (X : Polynomial R).natDegree ≤ 1))

theorem endpoint (φ : F →+* R) (a x : σ → R) (p : MvPolynomial σ F) :
    (alongLine φ a x p).eval 1 = p.eval₂ φ x := by
  change (Polynomial.evalRingHom 1) (MvPolynomial.eval₂Hom _ _ p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hh : (Polynomial.evalRingHom 1).comp (Polynomial.C.comp φ) = φ := by ext; simp
  simp [hh, lineCoord]

/-- The univariate degree of the affine substitution is at most total degree. -/
theorem degree_bound (φ : F →+* R) (a x : σ → R) (p : MvPolynomial σ F) :
    (alongLine φ a x p).natDegree ≤ p.totalDegree := by
  classical
  rw [alongLine, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  calc
    _ ≤ (m.prod fun i e => (lineCoord a x i)^e).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ m.support, ((lineCoord a x i) ^ m i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m.support, m i := by
      apply Finset.sum_le_sum
      intro i _
      simpa using natDegree_pow_le_of_le (m i) (line_degree a x i)
    _ ≤ _ := MvPolynomial.le_totalDegree hm

end Amplitude.Taylor
