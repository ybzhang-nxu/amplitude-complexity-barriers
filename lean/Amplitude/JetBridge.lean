import Amplitude.JetCompiler
import Amplitude.UpstreamBridge

namespace Amplitude.Bridge
open scoped RatFunc

/-- A legal regular-centered shared rational program suffices for the external
bound once its truncated output has a regular lift with permanent special
fiber. Its division-free tape and gate budget are constructed in this theorem. -/
theorem lower_bound_of_centered_program :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ S d out : ℕ,
      ∀ s : ℕ → JetCompiler.Series (RatFunc ℂ) (Fin k × Fin k),
      (∀ i < S, JetCompiler.Rule s i) → out < S →
      ∀ r : MvPolynomial (Fin k × Fin k) (PowerSeries ℂ),
      MvPolynomial.map (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))
          (∑ n ∈ Finset.range (d+1), PowerSeries.coeff n (s out)) =
        MvPolynomial.map (HahnSeries.ofPowerSeries ℤ ℂ) r →
      MvPolynomial.map PowerSeries.constantCoeff r = Statement.perm ℂ k →
      Statement.Beyond c k (S * (7*(d+1)^2) + d + 2) := by
  obtain ⟨c, hc, k₀, bound⟩ := lower_bound_of_rational_family
  refine ⟨c, hc, k₀, fun k hk S d out s legal hout r lift spec => ?_⟩
  exact bound k hk _ _ r (JetCompiler.compile_output s S d out legal hout) lift spec

end Amplitude.Bridge
