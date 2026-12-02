import Solution

namespace Amplitude.Bridge

open scoped RatFunc

/-- Quantitative consequence of a supplied permanent reduction. The premise
has exactly the Laurent-series border semantics of the pinned upstream.
The circuit construction giving this premise for scattering is in the SM. -/
theorem lower_bound_of_reduction :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s : ℕ,
      Statement.Approximates (Statement.perm ℂ k) s → Statement.Beyond c k s := by
  obtain ⟨c, hc, h⟩ := Solution.mainTheoremApprox.{0}
  obtain ⟨k₀, hk⟩ := h 0
  exact ⟨c, hc, k₀, fun k hkl s hred => (hk ℂ k hkl s).2 (by decide) hred⟩

/-- A Laurent-output circuit with a power-series lift for every coefficient
meets the pinned upstream border definition. Its zero coefficients specialize
coefficientwise by the constant-coefficient homomorphism. -/
theorem approximates_of_regular_lift {F V : Type} [Field F]
    (r : MvPolynomial V (PowerSeries F)) (s : ℕ)
    (hc : Statement.Computes (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F) r) s) :
    Statement.Approximates (MvPolynomial.map PowerSeries.constantCoeff r) s := by
  refine ⟨_, hc, fun d i hi => ?_⟩
  simp only [MvPolynomial.coeff_map]
  change ((r.coeff d : PowerSeries F) : LaurentSeries F).coeff i = _
  rw [PowerSeries.coeff_coe]
  by_cases h0 : i = 0
  · subst i
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [lt_of_le_of_ne hi h0, h0]

/-- The permanent estimate now takes an actual division-free circuit over
Laurent coefficients and its regular lift, rather than a border predicate. -/
theorem lower_bound_of_regular_lift :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s : ℕ,
      ∀ r : MvPolynomial (Fin k × Fin k) (PowerSeries ℂ),
      MvPolynomial.map PowerSeries.constantCoeff r = Statement.perm ℂ k →
      Statement.Computes (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ ℂ) r) s →
      Statement.Beyond c k s := by
  obtain ⟨c,hc,k₀,h⟩ := lower_bound_of_reduction
  refine ⟨c,hc,k₀,fun k hk s r hlim hcost => h k hk s ?_⟩
  rw [← hlim]
  exact approximates_of_regular_lift r s hcost

/-- Transport the entire shared tape through a coefficient-ring map.
Constants and variable leaves retain their original gate counts. -/
theorem computes_map {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {f : MvPolynomial V R} {s : ℕ} (h : Statement.Computes f s) :
    Statement.Computes (MvPolynomial.map φ f) s := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun j => MvPolynomial.map φ (l j), ?_, k, hk, rfl⟩
  intro j hj
  rcases hl j hj with ⟨v,hv⟩ | ⟨a,ha⟩ | ⟨u,hu,v,hv,he⟩ | ⟨u,hu,v,hv,he⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u,hu,v,hv,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u,hu,v,hv,by simp [he]⟩))

/-- Upstream uses X_(σ i,i); transposing the names of the independent
inputs identifies it with the row convention X_(i,σ i) in the Letter. -/
theorem eval_permanent {R : Type} [CommSemiring R] (k : ℕ) (x : Fin k → Fin k → R) :
    MvPolynomial.eval (fun ij : Fin k × Fin k => x ij.2 ij.1) (Statement.perm R k) =
      ∑ p : Equiv.Perm (Fin k), ∏ i, x i (p i) := by
  simp [Statement.perm]

/-- A division-free tape with rational-function constants over ℂ(t) has the
same size after embedding into Laurent series. A regular output lifting
the permanent is enough for the quantitative conclusion. -/
theorem lower_bound_of_rational_family :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s : ℕ,
      ∀ q : MvPolynomial (Fin k × Fin k) (RatFunc ℂ),
      ∀ r : MvPolynomial (Fin k × Fin k) (PowerSeries ℂ),
      Statement.Computes q s →
      MvPolynomial.map (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)) q =
        MvPolynomial.map (HahnSeries.ofPowerSeries ℤ ℂ) r →
      MvPolynomial.map PowerSeries.constantCoeff r = Statement.perm ℂ k →
      Statement.Beyond c k s := by
  obtain ⟨c,hc,k₀, h⟩ := lower_bound_of_regular_lift
  refine ⟨c,hc,k₀,fun k hk s q r hq hl hr => h k hk s r hr ?_⟩
  rw [← hl]
  exact computes_map _ hq

end Amplitude.Bridge
