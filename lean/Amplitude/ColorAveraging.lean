import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Tactic

namespace Amplitude.ColorSupport

open MeasureTheory Set

/-- For a connected topological group, a nontrivial orbit cannot be constant
on any open set. In the application, the action is on the projective color
space and a full-modulus overlap is equality of projective lines. -/
theorem orbit_fiber_complement_dense {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] [MulAction G X]
    (x y : X) (moves : ∃ g : G, g • x ≠ x) : Dense {g : G | g • x ≠ y} := by
  classical
  apply dense_iff_inter_open.mpr
  intro V hV hne
  by_contra h
  have flat (v : G) (hv : v ∈ V) : v • x = y := by
    by_contra hn
    exact h ⟨v,hv,hn⟩
  obtain ⟨v,hv⟩ := hne
  have hl : IsLocallyConstant (fun t : G => t • x) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    let f := fun t : G => (v * a⁻¹) * t
    have hf : Continuous f := continuous_const.mul continuous_id
    refine ⟨f ⁻¹' V, hV.preimage hf, ?_, ?_⟩
    · simpa [f] using hv
    · intro t ht
      have heq := (flat (f t) ht).trans (flat v hv).symm
      have acted := congrArg (fun z : X => a • (v⁻¹ • z)) heq
      simpa [f, mul_smul] using acted
  obtain ⟨g,hg⟩ := moves
  exact hg (by simpa using hl.apply_eq_of_preconnectedSpace g 1)

/-- Simultaneously avoid any finite list of projective equalities. -/
theorem finite_orbit_avoidance {G X ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousSMul G X] [Fintype ι] (x y : ι → X)
    (moves : ∀ i, ∃ g : G, g • x i ≠ x i) : ∃ g : G, ∀ i, g • x i ≠ y i := by
  classical
  have aux (s : Finset ι) : Dense {g : G | ∀ i ∈ s, g • x i ≠ y i} := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      have ho : IsOpen {g : G | g • x i ≠ y i} :=
        isClosed_singleton.isOpen_compl.preimage (continuous_id.smul continuous_const)
      simpa [Set.inter_def] using
        (orbit_fiber_complement_dense (x i) (y i) (moves i)).inter_of_isOpen_left ih ho
  obtain ⟨g,hg⟩ := (aux Finset.univ).nonempty
  exact ⟨g,fun i => hg i (Finset.mem_univ i)⟩

/-- Compact Haar-averaging step for arbitrary, independently chosen local
bases. B parametrizes the bases; μ is any probability on G positive on open
sets, as holds for normalized Haar measure on SU(N). The representation input
is the existence of a rotation with strict entry bound for each individual basis.
The rotation for a whole list is chosen by this theorem. -/
theorem compact_common_rotation {B G : Type*}
    [TopologicalSpace B] [CompactSpace B] [Nonempty B] [FirstCountableTopology B]
    [LocallyCompactSpace B] [TopologicalSpace G] [CompactSpace G] [Nonempty G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (m : B → G → ℝ) (hm : Continuous m.uncurry)
    (positive : ∀ b g, 0 < m b g) (atMostOne : ∀ b g, m b g ≤ 1)
    (strict : ∀ b, ∃ g, m b g < 1) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∀ (n : ℕ) (b : Fin n → B),
      ∃ g, (∏ i, m (b i) g) ≤ c^n := by
  let f := fun b g => Real.log (m b g)
  have hf : Continuous f.uncurry := hm.log (fun bg => (positive bg.1 bg.2).ne')
  have fc (b : B) : Continuous (f b) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have fi (b : B) : Integrable (f b) μ :=
    (fc b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let mean := fun b => ∫ g, f b g ∂μ
  have mc : Continuous mean := by
    simpa only [Measure.restrict_univ, mean] using
      continuous_parametric_integral_of_continuous (μ := μ) hf (isCompact_univ (X := G))
  have neg (b : B) : mean b < 0 := by
    obtain ⟨g,hg⟩ := strict b
    have nonneg : 0 ≤ fun g => -(f b g) := fun g =>
      neg_nonneg.mpr (Real.log_nonpos (positive b g).le (atMostOne b g))
    have h := (fc b).neg.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (HasCompactSupport.of_compactSpace _) nonneg
      (x := g) (neg_ne_zero.mpr (Real.log_neg (positive b g) hg).ne)
    change 0 < ∫ g, -(f b g) ∂μ at h
    rw [integral_neg] at h
    exact neg_pos.mp h
  obtain ⟨bmax,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty mc.continuousOn
  refine ⟨Real.exp (mean bmax), Real.exp_pos _, ?_, ?_⟩
  · simpa using (Real.exp_lt_exp.mpr (neg bmax))
  · intro n b
    let F := fun g => ∑ i, f (b i) g
    have Fc : Continuous F := continuous_finsetSum _ (fun i _ => fc (b i))
    have Fi : Integrable F μ := Fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨g,_,hg⟩ := isCompact_univ.exists_isMinOn univ_nonempty Fc.continuousOn
    have hmin : F g ≤ ∫ u, F u ∂μ := by
      calc
        F g = ∫ _ : G, F g ∂μ := by simp
        _ ≤ ∫ u, F u ∂μ := integral_mono (integrable_const _) Fi (fun u => hg (mem_univ u))
    have hint : (∫ u, F u ∂μ) = ∑ i, mean (b i) := by
      simpa only [F, mean] using
        integral_finsetSum (μ := μ) Finset.univ (f := fun i => f (b i)) (fun i _ => fi (b i))
    have hle : F g ≤ n * mean bmax := calc
      _ ≤ ∫ u, F u ∂μ := hmin
      _ = ∑ i, mean (b i) := hint
      _ ≤ ∑ _ : Fin n, mean bmax := Finset.sum_le_sum (fun i _ => hmax (mem_univ (b i)))
      _ = _ := by simp
    refine ⟨g, ?_⟩
    have ex := Real.exp_le_exp.mpr hle
    simpa only [F, f, Real.exp_sum, Real.exp_log (positive _ _), Real.exp_nat_mul] using ex

end Amplitude.ColorSupport
