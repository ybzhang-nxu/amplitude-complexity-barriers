import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Amplitude.ColorSupport

/-- Power coefficients of the primitive cubic root: the norm of a+bω+cω²,
squared, using ω=(-1+i√3)/2. -/
theorem cubic_fourier_norm (a b c : ℝ) :
    (a - (b+c)/2)^2 + (Real.sqrt 3 * (b-c)/2)^2 =
      a^2 + b^2 + c^2 - a*b - a*c - b*c := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  linear_combination (b-c)^2 / 4 * h

/-- Squared modulus of an off-diagonal entry after the 3-point DFT acts on
any real traceless normalized diagonal. The inverse DFT reverses the imaginary
part, leaving the same square. -/
theorem real_cartan_fourier (a b c : ℝ) (trace_zero : a+b+c=0)
    (unit : a^2+b^2+c^2=1) :
    ((a - (b+c)/2)^2 + (Real.sqrt 3 * (b-c)/2)^2)/9 = 1/6 := by
  rw [cubic_fourier_norm]
  linear_combination unit / 6 - (a+b+c) * trace_zero / 18

/-- The unnormalized Hilbert--Schmidt orthogonal basis: six root units and
diag(1,-1,0), diag(1,1,-2). -/
def colorEntry (v : Fin 8) (i j : Fin 3) : ℤ :=
  match v with
  | 0 => if i=0 ∧ j=1 then 1 else 0
  | 1 => if i=0 ∧ j=2 then 1 else 0
  | 2 => if i=1 ∧ j=0 then 1 else 0
  | 3 => if i=1 ∧ j=2 then 1 else 0
  | 4 => if i=2 ∧ j=0 then 1 else 0
  | 5 => if i=2 ∧ j=1 then 1 else 0
  | 6 => if i=j then (if i=0 then 1 else if i=1 then -1 else 0) else 0
  | 7 => if i=j then (if i=2 then -2 else 1) else 0

def colorNormSq (u : Fin 8) : ℤ := ∑ i, ∑ j, (colorEntry u i j)^2

/-- Coefficient of ω^m in 3·Tr(u† F v F†), before normalizing u,v.
The conjugate Fourier phase contributes -j*s modulo three. -/
def fourierExponent (i j r s : Fin 3) : Nat :=
  (i.val*r.val + 2*j.val*s.val)%3

def phaseCoefficient (u v : Fin 8) (m : Nat) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
    if fourierExponent i j r s=m then
      colorEntry u i j * colorEntry v r s else 0

def adjointSqNumerator (u v : Fin 8) : ℤ :=
  let a := phaseCoefficient u v 0
  let b := phaseCoefficient u v 1
  let c := phaseCoefficient u v 2
  a^2+b^2+c^2-a*b-a*c-b*c

def adjointSqDenominator (u v : Fin 8) : ℤ :=
  9 * colorNormSq u * colorNormSq v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
/-- The 64 rational squares, classified by root/root, mixed, Cartan/Cartan.
Cross multiplication keeps this computation over exact integers. -/
theorem adjoint_dft_table : ∀ u v : Fin 8,
    0 < adjointSqDenominator u v ∧
    (if u.val < 6 ∧ v.val < 6 then 9 * adjointSqNumerator u v = adjointSqDenominator u v
     else if u.val < 6 ∨ v.val < 6 then 6 * adjointSqNumerator u v = adjointSqDenominator u v
     else adjointSqNumerator u v = 0) := by decide +kernel

/-- Cubic phases in the complex plane, with exponents taken modulo three. -/
noncomputable def cubicPhase (m : Nat) : ℂ :=
  if m%3=0 then 1 else if m%3=1 then ⟨-1/2, Real.sqrt 3 / 2⟩
  else ⟨-1/2, -Real.sqrt 3 / 2⟩

open scoped ComplexConjugate

private theorem phase_times_conj (a b : Fin 3) :
    cubicPhase a.val * conj (cubicPhase b.val) = cubicPhase (a.val + 2*b.val) := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [cubicPhase, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem fourier_pair (i j r s : Fin 3) :
    cubicPhase (i.val*r.val) * conj (cubicPhase (j.val*s.val)) =
      cubicPhase (fourierExponent i j r s) := by
  let a : Fin 3 := ⟨(i.val*r.val)%3, Nat.mod_lt _ (by decide)⟩
  let b : Fin 3 := ⟨(j.val*s.val)%3, Nat.mod_lt _ (by decide)⟩
  have equalExponents :
      (a.val + 2*b.val)%3 = fourierExponent i j r s := by
    simp only [a, b, fourierExponent, Nat.mul_assoc]
    omega
  simpa only [cubicPhase, a, b, Nat.mod_mod, equalExponents,
    show fourierExponent i j r s % 3 = fourierExponent i j r s by simp [fourierExponent]]
    using phase_times_conj a b

/-- The unnormalized Hilbert–Schmidt overlap of the two integer basis
matrices under conjugation by the unnormalized DFT with F_ir = ω^(i*r). -/
noncomputable def fourierOverlap (u v : Fin 8) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
    ((colorEntry u i j * colorEntry v r s : ℤ) : ℂ) *
    (cubicPhase (i.val*r.val) * conj (cubicPhase (j.val*s.val)))

private theorem phase_decomposition (z : ℤ) (m : Nat) (hm : m<3) :
    (z:ℂ)*cubicPhase m =
    ((if m=0 then z else 0 : ℤ):ℂ)*cubicPhase 0 +
    ((if m=1 then z else 0 : ℤ):ℂ)*cubicPhase 1 +
    ((if m=2 then z else 0 : ℤ):ℂ)*cubicPhase 2 := by
  interval_cases m <;> simp

theorem overlap_coefficients (u v : Fin 8) :
    fourierOverlap u v =
      (phaseCoefficient u v 0 : ℂ)*cubicPhase 0 +
      (phaseCoefficient u v 1 : ℂ)*cubicPhase 1 +
      (phaseCoefficient u v 2 : ℂ)*cubicPhase 2 := by
  unfold fourierOverlap phaseCoefficient
  simp_rw [fourier_pair]
  simp_rw [phase_decomposition _ (fourierExponent _ _ _ _) (Nat.mod_lt _ (by decide : 0<3))]
  simp [Int.cast_sum, Finset.sum_add_distrib, Finset.sum_mul]

/-- Dividing the modulus squared by 9 normalizes F on both sides; dividing
by the squared lengths of the two basis vectors normalizes those vectors. -/
theorem normalized_dft_overlap (u v : Fin 8) :
    Complex.normSq (fourierOverlap u v) / (adjointSqDenominator u v : ℝ) =
      (if u.val < 6 ∧ v.val < 6 then 1/9 else if u.val < 6 ∨ v.val < 6 then 1/6 else 0) := by
  have hnorm : Complex.normSq (fourierOverlap u v) = (adjointSqNumerator u v : ℝ) := by
    rw [overlap_coefficients]
    let a : ℝ := phaseCoefficient u v 0
    let b : ℝ := phaseCoefficient u v 1
    let c : ℝ := phaseCoefficient u v 2
    have h := cubic_fourier_norm a b c
    unfold adjointSqNumerator
    push_cast
    norm_num [Complex.normSq_apply, cubicPhase, Complex.mul_re, Complex.mul_im]
    dsimp [a,b,c] at h
    linear_combination h
  rw [hnorm]
  obtain ⟨hp,h⟩ := adjoint_dft_table u v
  have hd : (0:ℝ) < (adjointSqDenominator u v : ℝ) := by exact_mod_cast hp
  split_ifs at h ⊢ with hh hh
  · field_simp
    exact_mod_cast (by linarith : adjointSqNumerator u v * 9 = adjointSqDenominator u v)
  · field_simp
    exact_mod_cast (by linarith : adjointSqNumerator u v * 6 = adjointSqDenominator u v)
  · simp [h]

/-- Actual complex coefficient with the one-leg vectors normalized to unit
Hilbert--Schmidt norm and the conjugating Fourier matrix divided by √3. -/
noncomputable def adjointEntry (u v : Fin 8) : ℂ :=
  fourierOverlap u v / (Real.sqrt (adjointSqDenominator u v : ℝ) : ℂ)

theorem adjointEntry_sq (u v : Fin 8) :
    ‖adjointEntry u v‖^2 =
      (if u.val < 6 ∧ v.val < 6 then 1/9 else if u.val < 6 ∨ v.val < 6 then 1/6 else 0) := by
  have hd : (0:ℝ) < (adjointSqDenominator u v : ℝ) := by exact_mod_cast (adjoint_dft_table u v).1
  rw [adjointEntry, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd.le, Complex.sq_norm]
  exact normalized_dft_overlap u v

theorem adjointEntry_uniform_bound (u v : Fin 8) : ‖adjointEntry u v‖^2 ≤ 1/6 := by
  rw [adjointEntry_sq]; split_ifs <;> norm_num

theorem adjointEntry_attains_bound : ‖adjointEntry 0 6‖^2 = 1/6 := by
  rw [adjointEntry_sq]; norm_num

end Amplitude.ColorSupport
