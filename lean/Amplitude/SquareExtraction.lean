import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace Amplitude.SquareExtraction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal square root of 1 + y z, defined over any commutative rational algebra. -/
noncomputable def root (y : R) : PowerSeries R :=
  PowerSeries.rescale y (PowerSeries.binomialSeries R (1/2 : ℚ))

theorem root_sq (y : R) : root y ^ 2 = 1 + PowerSeries.C y * PowerSeries.X := by
  have h : (PowerSeries.binomialSeries R (1/2 : ℚ)) ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using (PowerSeries.binomialSeries_nat (A := R) (R := ℚ) 1)
  simpa [root, PowerSeries.rescale_X] using congrArg (PowerSeries.rescale y) h

omit [Algebra ℚ R] in
private theorem trunc_prod_congr {ι : Type*} (n : ℕ) (s : Finset ι)
    (f g : ι → PowerSeries R) (h : ∀ i ∈ s, (f i).trunc n = (g i).trunc n) :
    (∏ i ∈ s, f i).trunc n = (∏ i ∈ s, g i).trunc n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [← PowerSeries.trunc_trunc_mul_trunc (n := n), h a (by simp)]
    rw [ih (fun i hi => h i (by simp [hi]))]
    simp

private noncomputable def linear (y : R) : Polynomial R :=
  1 + Polynomial.C y * Polynomial.X

omit [Algebra ℚ R] in
private theorem linear_coeff (y : R) : (linear y).coeff 1 = y := by
  simp [linear, Polynomial.coeff_one]

omit [Algebra ℚ R] in
private theorem linear_degree (y : R) : (linear y).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le

/-- Coefficient interpolation step of the full-weight reduction:
each square root may be replaced by its first k+1 coefficients. -/
theorem permanent_coefficient (k : ℕ) (Y : Fin k → Fin k → R) :
    (∑ σ : Equiv.Perm (Fin k), ∏ i, ((root (Y i (σ i))).trunc (k+1))^2 :
       Polynomial R).coeff k = ∑ σ : Equiv.Perm (Fin k), ∏ i, Y i (σ i) := by
  classical
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  let f (i : Fin k) := ((root (Y i (σ i))).trunc (k+1))^2
  let g (i : Fin k) := linear (Y i (σ i))
  have eqt := trunc_prod_congr (R := R) (k+1) Finset.univ
     (fun i => (f i : PowerSeries R)) (fun i => (g i : PowerSeries R)) (by
        intro i _
        simp [f, g, linear, Polynomial.coe_pow, PowerSeries.trunc_trunc_pow, root_sq])
  have hcoeff := congrArg (fun p : Polynomial R => p.coeff k) eqt
  have he : (∏ i, f i).coeff k = (∏ i, g i).coeff k := by
    have coeprod (h : Fin k → Polynomial R) :
        ((∏ i, h i : Polynomial R) : PowerSeries R) = ∏ i, (h i : PowerSeries R) :=
      by simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
           map_prod (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* PowerSeries R) h Finset.univ
    simpa [PowerSeries.coeff_trunc, ← coeprod] using hcoeff
  change (∏ i, f i).coeff k = _
  rw [he]
  have top := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) g 1
      (fun i _ => linear_degree _)
  simpa [g, linear_coeff] using top

end Amplitude.SquareExtraction
