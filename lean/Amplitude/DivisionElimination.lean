import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

namespace Amplitude.Jet
open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- Coefficient operations on jets. For each n the product uses the n+1
pairs of the antidiagonal of n. -/
def convolution (f g : ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

/-- Invert a jet recursively using only addition, negation, multiplication,
and v, the supplied inverse of its constant coefficient. -/
def reciprocal (f : ℕ → R) (v : R) (n : ℕ) : R :=
  if n = 0 then v else
    -v * ∑ p ∈ antidiagonal n,
      if _h : p.2 < n then f p.1 * reciprocal f v p.2 else 0
termination_by n

theorem reciprocal_correct (f : PowerSeries R) (u : Rˣ) (n : ℕ) :
    reciprocal (fun i => coeff i f) (↑u⁻¹) n = coeff n (invOfUnit f u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [reciprocal, coeff_invOfUnit]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false]
      congr 1
      apply sum_congr rfl
      intro p _
      by_cases hp : p.2 < n
      · simp [hp, ih _ hp]
      · simp [hp]

/-- At a division gate q=f/g with g(0) a unit, the triangular, division-free
coefficient construction agrees with the original quotient at each order. -/
theorem quotient_correct (f g q : PowerSeries R) (u : Rˣ) (hu : constantCoeff g = u)
    (hq : q*g=f) (n : ℕ) :
    convolution (fun i => coeff i f) (reciprocal (fun i => coeff i g) ↑u⁻¹) n =
      coeff n q := by
  have eq : f * g.invOfUnit u = q := by rw [← hq, mul_assoc, mul_invOfUnit g u hu, mul_one]
  rw [← eq, coeff_mul]
  simp [convolution, reciprocal_correct]

/-- Number of pairs in all coefficient convolutions through degree d.
Multiplication and the triangular inverse each fit this bound. -/
theorem convolution_work (d : ℕ) :
    (∑ n ∈ range (d+1), (antidiagonal n).card) ≤ (d+1)^2 := by
  simp only [Nat.card_antidiagonal]
  calc
    _ ≤ ∑ _n ∈ range (d+1), (d+1) := by
      apply sum_le_sum
      intro i hi
      exact Nat.succ_le_of_lt (mem_range.mp hi)
    _ = _ := by simp [sq]

/-- Output reconstruction after specializing a polynomial of degree at most d. -/
theorem recover_polynomial (f : Polynomial R) (d : ℕ) (h : f.natDegree ≤ d) :
    (trunc (d+1) (f : PowerSeries R)).eval 1 = f.eval 1 := by
  rw [trunc_coe_eq_self (by omega : f.natDegree < d+1)]

/-- Truncation and coefficient specialization commute. Specializing after
the jet computation recovers the value of the polynomial limit at one. -/
theorem recover_after_specialization {S : Type*} [CommRing S] (π : R →+* S)
    (f : PowerSeries R) (p : Polynomial S) (h : f.map π = (p : PowerSeries S))
    (d : ℕ) (hd : p.natDegree ≤ d) :
    ((trunc (d+1) f).map π).eval 1 = p.eval 1 := by
  rw [← trunc_map, h, trunc_coe_eq_self (by omega : p.natDegree < d+1)]

/-- A gate reads registers already computed in the straight-line program.
The divisor's scalar unit and its inverse are constants of the new program. -/
inductive Gate (R : Type*) [CommRing R] where
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ) (u : Rˣ)

noncomputable def seriesGate (r : ℕ → PowerSeries R) : Gate R → PowerSeries R
  | .add i j => r i + r j
  | .sub i j => r i - r j
  | .mul i j => r i * r j
  | .div i j u => r i * (r j).invOfUnit u

def coefficientGate (r : ℕ → ℕ → R) : Gate R → ℕ → R
  | .add i j => fun n => r i n + r j n
  | .sub i j => fun n => r i n - r j n
  | .mul i j => convolution (r i) (r j)
  | .div i j u => convolution (r i) (reciprocal (r j) ↑u⁻¹)

/-- Each RHS uses only as many coefficients of the input registers as the
desired output order. In particular the lookup from a shared register is
independent of how many later gates read that register. -/
theorem coefficientGate_correct (r : ℕ → PowerSeries R) (g : Gate R) (n : ℕ) :
    coefficientGate (fun i j => coeff j (r i)) g n = coeff n (seriesGate r g) := by
  cases g <;> simp [coefficientGate, seriesGate, convolution, coeff_mul, reciprocal_correct]

def run {V : Type*} (step : (ℕ → V) → Gate R → V) :
    List (ℕ × Gate R) → (ℕ → V) → (ℕ → V)
  | [], r => r
  | (i,g) :: gs, r => run step gs (Function.update r i (step r g))

/-- Induction over a shared arithmetic register program transports the
single-gate elimination to sequences of arbitrary finite length. -/
theorem run_correct (p : List (ℕ × Gate R)) (r : ℕ → PowerSeries R) (i n : ℕ) :
    run coefficientGate p (fun i j => coeff j (r i)) i n =
      coeff n (run seriesGate p r i) := by
  induction p generalizing r with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨j,g⟩ := a
    simp only [run]
    have e : (Function.update (fun i n => coeff n (r i)) j
                (coefficientGate (fun i n => coeff n (r i)) g)) =
             fun i n => coeff n ((Function.update r j (seriesGate r g)) i) := by
      funext k m
      by_cases h : k = j
      · subst k
        simp [coefficientGate_correct]
      · simp [Function.update_of_ne h]
    rw [e, ih]

/-- A finite prefix suffices to compute the reciprocal prefix. -/
theorem reciprocal_local (f g : ℕ → R) (v : R) (n : ℕ)
    (eq : ∀ i ≤ n, f i = g i) : reciprocal f v n = reciprocal g v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [reciprocal, reciprocal]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false]
      congr 1
      apply sum_congr rfl
      intro p hp
      have hs := Finset.mem_antidiagonal.mp hp
      by_cases h2 : p.2 < n
      · simp [h2, eq _ (by omega : p.1 ≤ n), ih _ h2 (fun j hj => eq j (by omega))]
      · simp [h2]

/-- A finite family of divisors admits one regular scalar expansion point.
The variables of the on-shell chart need not be coordinates on all of affine
space: the denominators of the chart itself can occur among these polynomials. -/
theorem regular_center {K σ ι : Type*} [Field K] [Infinite K] (s : Finset ι)
    (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ a : σ → K, ∀ i ∈ s, MvPolynomial.eval a (f i) ≠ 0 := by
  classical
  have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  obtain ⟨a,ha⟩ : ∃ a : σ → K, MvPolynomial.eval a (∏ i ∈ s, f i) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun a => by simpa using h a)
  exact ⟨a, Finset.prod_ne_zero_iff.mp (by simpa using ha)⟩

/-- For divisors depending on a limit parameter, the common expansion center
can still be chosen over the constant field. Each divisor retains a nonzero
coefficient as a polynomial in the parameter. -/
theorem regular_parametric_center {K σ ι : Type*} [Field K] [Infinite K] (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ K)) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ a : σ → K, ∀ i ∈ s, (f i).map (MvPolynomial.eval a) ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := regular_center s (fun i => (f i).leadingCoeff)
    (fun i hi => Polynomial.leadingCoeff_ne_zero.mpr (hf i hi))
  refine ⟨a, fun i hi hzero => ha i hi ?_⟩
  have eq := congrArg (fun p : Polynomial K => p.coeff (f i).natDegree) hzero
  simpa [Polynomial.coeff_map, Polynomial.coeff_natDegree] using eq

/-- At the output gate only, the regular denominator has a unit constant
coefficient over the specialization ring. Its quotient therefore lifts before
specialization, even if some intermediate circuit coefficients have poles. -/
theorem regular_quotient_reconstruction {S : Type*} [CommRing S] (π : R →+* S)
    (num den : PowerSeries R) (u : Rˣ) (hu : constantCoeff den = u) (p : Polynomial S)
    (identity : num.map π = (p : PowerSeries S) * den.map π) (d : ℕ) (hd : p.natDegree ≤ d) :
    ((trunc (d+1) (num * den.invOfUnit u)).map π).eval 1 = p.eval 1 := by
  apply recover_after_specialization π _ p _ d hd
  rw [map_mul, identity, mul_assoc, ← map_mul, mul_invOfUnit den u hu, map_one, mul_one]

end Amplitude.Jet
