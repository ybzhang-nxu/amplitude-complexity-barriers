import Amplitude.DFT

namespace Amplitude.ColorSupport

open scoped ComplexConjugate

/-- Any normalized real diagonal generator in the fixed matrix-unit frame. -/
structure RealDiagonal where
  val : Fin 3 → ℝ
  traceless : ∑ r, val r = 0
  normalized : ∑ r, (val r)^2 = 1

/-- Every matrix-unit/real-Cartan color. Different choices of normalized
Cartan vectors may be used on different external legs. -/
inductive FourierColor where
  | root (a b : Fin 3) (distinct : a ≠ b)
  | cartan (h : RealDiagonal)

noncomputable def phasePair (a r b s : Fin 3) :=
  cubicPhase (a.val*r.val) * conj (cubicPhase (b.val*s.val))

private lemma phase_unit (t : ℕ) : ‖cubicPhase t‖^2 = 1 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold cubicPhase
  split_ifs <;> norm_num <;> nlinarith

private lemma phasePair_swap (a r b s : Fin 3) :
    phasePair a r b s = phasePair r a s b := by simp only [phasePair, Nat.mul_comm]

private lemma phasePair_self (a r : Fin 3) : phasePair a r a r = 1 := by
  rw [phasePair, Complex.mul_conj, ← Complex.sq_norm, phase_unit]
  norm_num

private lemma phasePair_norm (a r b s : Fin 3) : ‖phasePair a r b s‖^2 = 1 := by
  rw [phasePair,norm_mul, mul_pow, Complex.norm_conj, phase_unit, phase_unit, mul_one]

noncomputable def mixedOverlap (a b : Fin 3) (h : RealDiagonal) : ℂ :=
  (∑ r, (h.val r : ℂ) * phasePair a r b r)/3

private lemma mixed_abs (a b : Fin 3) (h : RealDiagonal) (hab : a ≠ b) :
    ‖mixedOverlap a b h‖^2 = 1/6 := by
  have ht := h.traceless
  have hu := h.normalized
  simp only [Fin.sum_univ_three] at ht hu
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hfour : (Real.sqrt 3)^4 = 9 := by nlinarith [sq_nonneg (Real.sqrt 3)]
  have hn := real_cartan_fourier (h.val 0) (h.val 1) (h.val 2) ht hu
  rw [mixedOverlap, Complex.sq_norm, Complex.normSq_apply]
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    norm_num [Fin.sum_univ_three, phasePair, cubicPhase, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
    convert hn using 1
    ring_nf <;> simp only [hfour, hs] <;> ring

/-- Entries of Tr(A† F B F†) for unitarily normalized F. A root matrix
selects one pair of indices; a diagonal matrix supplies one sum. -/
noncomputable def realCartanEntry : FourierColor → FourierColor → ℂ
  | .root a b _, .root r s _ => phasePair a r b s/3
  | .root a b _, .cartan h => mixedOverlap a b h
  | .cartan h, .root r s _ => (∑ a, (h.val a : ℂ) * phasePair a r a s)/3
  | .cartan h, .cartan k =>
      (∑ a, (h.val a : ℂ) * ∑ r, (k.val r : ℂ) * phasePair a r a r)/3

noncomputable def FourierColor.matrixEntry : FourierColor → Fin 3 → Fin 3 → ℂ
  | .root a b _, i, j => if i=a then (if j=b then 1 else 0) else 0
  | .cartan h, i, j => if j=i then (h.val i : ℂ) else 0

/-- Relate all four closed-form cases to the full Fourier-conjugation trace
on the underlying normalized root or real-diagonal matrices. -/
theorem realCartanEntry_is_trace (u v : FourierColor) :
    realCartanEntry u v =
      (∑ i, ∑ j, u.matrixEntry i j *
        ∑ r, ∑ s, v.matrixEntry r s * phasePair i r j s)/3 := by
  cases u <;> cases v <;>
    simp [realCartanEntry, mixedOverlap, FourierColor.matrixEntry, ite_mul]

theorem realCartanEntry_uniform_bound (u v : FourierColor) :
    ‖realCartanEntry u v‖^2 ≤ 1/6 := by
  obtain ⟨a,b,hab⟩ | h := u <;> obtain ⟨r,s,hrs⟩ | k := v
  · change ‖phasePair _ _ _ _ / 3‖^2 ≤ _
    rw [norm_div, div_pow, phasePair_norm]
    norm_num
  · exact (mixed_abs a b k hab).le
  · change ‖(∑ _, _ * _)/3‖^2 ≤ _
    simpa only [mixedOverlap,phasePair_swap r _ s _] using (mixed_abs r s h hrs).le
  · have hz : (∑ r, (k.val r : ℂ)) = 0 := by exact_mod_cast k.traceless
    simp [realCartanEntry, phasePair_self, hz]

end Amplitude.ColorSupport
