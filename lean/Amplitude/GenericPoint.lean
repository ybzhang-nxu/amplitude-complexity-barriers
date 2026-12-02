import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib

namespace Amplitude.GenericPoint

/-- All gate numerators and denominators can share a single direction in the
infinite base field, even for a centre and a step in a larger function field. -/
theorem avoid_divisors {F K σ I : Type*} [Field F] [Infinite F] [Field K] [Algebra F K]
    (s : Finset I) (D : I → MvPolynomial σ K) (hn : ∀ j ∈ s, D j ≠ 0)
    (y : σ → K) (step : K) (hstep : step ≠ 0) :
    ∃ a : σ → F, ∀ j ∈ s,
      MvPolynomial.eval (fun i => y i + step * algebraMap F K (a i)) (D j) ≠ 0 := by
  classical
  let side (i : σ) (u : F) := y i + step * algebraMap F K u
  have hinf (i : σ) : (Set.range (side i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro u v huv
    exact (algebraMap F K).injective (mul_left_cancel₀ hstep (add_left_cancel huv))
  let P := ∏ j ∈ s, D j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  have hx : ∃ x ∈ Set.pi Set.univ (fun i => Set.range (side i)), MvPolynomial.eval x P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext_set _ hinf
    intro x hx
    simpa using h x hx
  obtain ⟨x, hx, hval⟩ := hx
  have pre (i : σ) : ∃ u, side i u = x i := hx i (Set.mem_univ _)
  choose a ha using pre
  refine ⟨a, ?_⟩
  have evals : ∏ j ∈ s, MvPolynomial.eval x (D j) ≠ 0 := by
    simpa [P] using hval
  have hx' : (fun i => y i + step * algebraMap F K (a i)) = x := funext ha
  simpa only [hx'] using Finset.prod_ne_zero_iff.mp evals

end Amplitude.GenericPoint
