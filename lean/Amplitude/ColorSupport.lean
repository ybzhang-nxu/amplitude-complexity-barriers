import Amplitude.RealCartan
import Amplitude.ColorAveraging
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

namespace Amplitude.ColorSupport

open scoped InnerProductSpace

/-- Two-projection estimate, for complex Hilbert spaces. -/
theorem two_projection_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P Q : Submodule ℂ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] :
    ‖P.starProjection + Q.starProjection‖ ≤ 1 + ‖P.starProjection.comp Q.starProjection‖ := by
  set c := ‖P.starProjection.comp Q.starProjection‖ with hcdef
  have hc : 0 ≤ c := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let u := P.starProjection x
  let v := Q.starProjection x
  have hu : P.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)
  have hv : Q.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem x)
  have hPv : ‖P.starProjection v‖ ≤ c * ‖v‖ := by
    simpa only [ContinuousLinearMap.comp_apply, hv] using
      (P.starProjection.comp Q.starProjection).le_opNorm v
  have hinner : RCLike.re (inner ℂ u v) ≤ c * (‖u‖ * ‖v‖) := by
    have hsame := P.inner_starProjection_left_eq_right u v
    rw [hu] at hsame
    rw [hsame]
    calc
      RCLike.re (inner ℂ u (P.starProjection v)) ≤ ‖u‖ * ‖P.starProjection v‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖u‖ * (c * ‖v‖) := mul_le_mul_of_nonneg_left hPv (norm_nonneg _)
      _ = _ := by ring
  have hmass : ‖u‖^2 + ‖v‖^2 ≤ ‖u+v‖ * ‖x‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) (u+v) x
    rw [inner_add_left, map_add] at h
    have hu' : RCLike.re (inner ℂ u x) = ‖u‖^2 := P.re_inner_starProjection_eq_normSq x
    have hv' : RCLike.re (inner ℂ v x) = ‖v‖^2 := Q.re_inner_starProjection_eq_normSq x
    simpa only [hu', hv'] using h
  have hsum : ‖u+v‖^2 ≤ (1+c)*(‖u‖^2 + ‖v‖^2) := by
    rw [norm_add_sq (𝕜 := ℂ)]
    nlinarith [mul_nonneg hc (sq_nonneg (‖u‖ - ‖v‖))]
  change ‖u+v‖ ≤ (1+c)*‖x‖
  have hb := hsum.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  by_cases hzero : ‖u+v‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖u+v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact (le_of_mul_le_mul_left (a := ‖u+v‖) (by nlinarith only [hb]) hpos)

/-- A finite ensemble of helicity tensors of total squared norm one. The two
projected masses may coincide by symmetry, but the inequality only needs the
stated lower bound on each. -/
theorem two_projection_mass {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P Q : Submodule ℂ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2)
    (hQ : p ≤ ∑ i, ‖Q.starProjection (x i)‖^2) :
    2*p-1 ≤ ‖P.starProjection.comp Q.starProjection‖ := by
  let T := P.starProjection + Q.starProjection
  have point (i : ι) :
      ‖P.starProjection (x i)‖^2 + ‖Q.starProjection (x i)‖^2 ≤ ‖T‖ * ‖x i‖^2 := by
    have hP' : RCLike.re (inner ℂ (P.starProjection (x i)) (x i)) = ‖P.starProjection (x i)‖^2 :=
      P.re_inner_starProjection_eq_normSq (x i)
    have hQ' : RCLike.re (inner ℂ (Q.starProjection (x i)) (x i)) = ‖Q.starProjection (x i)‖^2 :=
      Q.re_inner_starProjection_eq_normSq (x i)
    calc
      _ = RCLike.re (inner ℂ (T (x i)) (x i)) := by
        simp only [T, add_apply, inner_add_left, map_add, hP', hQ']
      _ ≤ ‖T (x i)‖ * ‖x i‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ (‖T‖ * ‖x i‖) * ‖x i‖ := mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have mass := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht, mul_one] at mass
  have hT : ‖T‖ ≤ 1 + ‖P.starProjection.comp Q.starProjection‖ := two_projection_norm P Q
  linarith

/-- Lower bound for the compression of a unitary when each finite-ensemble
vector is invariant under that unitary. -/
theorem invariant_compression_mass {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Submodule ℂ E) [P.HasOrthogonalProjection] (U : E ≃ₗᵢ[ℂ] E)
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hinv : ∀ i, U (x i) = x i) (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2) :
    2*p-1 ≤ ‖(P.starProjection.comp (U : E →L[ℂ] E)).comp P.starProjection‖ := by
  let Q := P.map (U.toLinearEquiv : E →ₗ[ℂ] E)
  have hfix (i : ι) : U.symm (x i) = x i :=
    (congrArg U.symm (hinv i).symm).trans (U.symm_apply_apply _)
  have hQ : p ≤ ∑ i, ‖Q.starProjection (x i)‖^2 := by
    simpa only [Q, Submodule.starProjection_map_apply, hfix, U.norm_map] using hP
  have heq : P.starProjection.comp Q.starProjection =
      ((P.starProjection.comp (U : E →L[ℂ] E)).comp P.starProjection).comp
        (U.symm : E →L[ℂ] E) := by
    ext y
    simp [Q, Submodule.starProjection_map_apply]
  have h := two_projection_mass P Q x p ht hP hQ
  simpa only [heq, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] using h

open scoped Matrix.Norms.L2Operator

/-- The operator norm of an M × M complex matrix is at most M times the
largest entry modulus. The proof bounds each row against a Euclidean vector
and sums the squared bounds. -/
theorem compression_norm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ M*c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let y := Matrix.toEuclideanLin A x
  change ‖y‖ ≤ (M:ℝ)*c*‖x‖
  have hrow (i : Fin M) : ‖y i‖ ≤ c * ∑ j, ‖x j‖ := by
    change ‖∑ j, A i j * x j‖ ≤ _
    calc
      _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ j, c * ‖x j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin M => (1:ℝ)) (fun j : Fin M => ‖x j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← EuclideanSpace.norm_sq_eq] at hcs
  have rowSum : ‖y‖^2 ≤ (M:ℝ)*(c*(∑ j, ‖x j‖))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin M, (c * (∑ j, ‖x j‖))^2 := Finset.sum_le_sum
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)
      _ = _ := by simp
  have hs : ‖y‖^2 ≤ ((M:ℝ)*c*‖x‖)^2 := by
    have hprod := mul_le_mul_of_nonneg_left hcs (show 0 ≤ (M:ℝ)*c^2 by positivity)
    nlinarith only [rowSum, hprod]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

/-- Restrict a product of one-leg matrix entries to any M labeled strings.
The string list may even contain repetitions. -/
theorem product_compression {M n : ℕ} {ι : Type*}
    (A : Fin n → ι → ι → ℂ) (strings : Fin M → Fin n → ι) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hA : ∀ i a b, ‖A i a b‖ ≤ c i) :
    ‖Matrix.of (fun s t : Fin M => ∏ i, A i (strings s i) (strings t i))‖
      ≤ M * ∏ i, c i := by
  apply compression_norm _ _ (Finset.prod_nonneg fun i _ => hc i)
  intro s t
  change ‖∏ i, A i (strings s i) (strings t i)‖ ≤ _
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hA i _ _)

/-- An orthonormal basis of the retained subspace identifies the physical
compression with its M × M matrix of overlaps. -/
theorem rank_compression_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : ℕ} (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (B : OrthonormalBasis (Fin M) ℂ P) (U : E ≃ₗᵢ[ℂ] E) (c : ℝ) (hc : 0 ≤ c)
    (entries : ∀ i j, ‖inner ℂ (B i : E) (U (B j : E))‖ ≤ c) :
    ‖(P.starProjection.comp (U : E →L[ℂ] E)).comp P.starProjection‖ ≤ M*c := by
  let A : Matrix (Fin M) (Fin M) ℂ := Matrix.of (fun i j => inner ℂ (B i : E) (U (B j : E)))
  have hA : ‖A‖ ≤ M*c := compression_norm A c hc entries
  let T := (P.orthogonalProjectionOnto.comp (U : E →L[ℂ] E)).comp P.subtypeL
  have hentry (i j : Fin M) : B.repr (T (B j)) i = A i j := by
    rw [B.repr_apply_apply]
    exact P.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  have hrepl (v : P) : B.repr (T v) = Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A (B.repr v) := by
    ext i
    nth_rw 1 [← B.sum_repr v]
    simp only [map_sum, map_smul, Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
      smul_eq_mul, hentry]
    change (∑ j, (B.repr v) j * A i j) = ∑ j, A i j * (B.repr v) j
    simp only [mul_comm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let v := P.orthogonalProjectionOnto x
  change ‖T v‖ ≤ (M:ℝ)*c*‖x‖
  calc
    ‖T v‖ = ‖B.repr (T v)‖ := (B.repr.norm_map _).symm
    _ = ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A (B.repr v)‖ := by rw [hrepl]
    _ ≤ ‖A‖ * ‖B.repr v‖ := (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A).le_opNorm _
    _ ≤ (M:ℝ)*c * ‖x‖ := mul_le_mul hA (by simpa only [B.repr.norm_map] using
      (P.norm_orthogonalProjectionOnto_apply_le x)) (norm_nonneg _) (by positivity)

/-- Full support estimate under one-leg overlap certificates: the retained
basis vectors have tensor-product rotation entries, bounded legwise by c. -/
theorem support_of_tensor_entries {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M n : ℕ} (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (B : OrthonormalBasis (Fin M) ℂ P) (U : E ≃ₗᵢ[ℂ] E)
    (entry : Fin M → Fin M → Fin n → ℂ) (c : Fin n → ℝ)
    (hc : ∀ l, 0 ≤ c l) (bound : ∀ i j l, ‖entry i j l‖ ≤ c l)
    (hprod : ∀ i j, inner ℂ (B i : E) (U (B j : E)) = ∏ l, entry i j l)
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hinv : ∀ i, U (x i) = x i) (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2) :
    2*p-1 ≤ M * ∏ l, c l := by
  apply (invariant_compression_mass P U x p ht hinv hP).trans
  refine rank_compression_norm P B U _ (Finset.prod_nonneg fun l _ => hc l) ?_
  intro i j
  rw [hprod, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => bound i j l)

/-- Arbitrary local bases with a compact averaging certificate. The same
rotation acts on every leg. Normalized invariant helicity amplitudes and the
tensor-product rule are the only many-leg representation inputs. -/
theorem compact_color_string_support {D G : Type*}
    [TopologicalSpace D] [CompactSpace D] [Nonempty D] [FirstCountableTopology D]
    [LocallyCompactSpace D] [TopologicalSpace G] [CompactSpace G] [Nonempty G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (m : D → G → ℝ) (hm : Continuous m.uncurry)
    (positive : ∀ b g, 0 < m b g) (atMostOne : ∀ b g, m b g ≤ 1)
    (strict : ∀ b, ∃ g, m b g < 1) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∀ {E ι : Type} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n M : ℕ} (localBases : Fin n → D)
      (P : Submodule ℂ E) [P.HasOrthogonalProjection] (B : OrthonormalBasis (Fin M) ℂ P)
      (U : G → E ≃ₗᵢ[ℂ] E) (entry : G → Fin M → Fin M → Fin n → ℂ)
      (_ : ∀ g i j l, ‖entry g i j l‖ ≤ m (localBases l) g)
      (_ : ∀ g i j, inner ℂ (B i : E) (U g (B j : E)) = ∏ l, entry g i j l)
      (x : ι → E) (p : ℝ) (_ : ∑ i, ‖x i‖^2 = 1)
      (_ : ∀ g i, U g (x i) = x i) (_ : p ≤ ∑ i, ‖P.starProjection (x i)‖^2),
      (2*p-1)/c^n ≤ M := by
  obtain ⟨c,hc,hlt,hrot⟩ := compact_common_rotation μ m hm positive atMostOne strict
  refine ⟨c,hc,hlt,?_⟩
  intro E ι _ _ _ n M bs P _ B U entry hbound hprod x p ht hinv hP
  obtain ⟨g,hproduct⟩ := hrot n bs
  have hmixed := support_of_tensor_entries P B (U g) (entry g) _
    (fun l => (positive (bs l) g).le) (hbound g) (hprod g) x p ht (hinv g) hP
  exact (div_le_iff₀ (pow_pos hc n)).mpr
    (hmixed.trans (mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg M)))

/-- The √6 exponent for any invariant ensemble and retained product strings
whose one-leg squared Fourier overlaps are bounded by 1/6. -/
theorem su3_support_from_fourier {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M n : ℕ} (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (B : OrthonormalBasis (Fin M) ℂ P) (U : E ≃ₗᵢ[ℂ] E)
    (entry : Fin M → Fin M → Fin n → ℂ)
    (bound : ∀ i j l, ‖entry i j l‖^2 ≤ 1/6)
    (hprod : ∀ i j, inner ℂ (B i : E) (U (B j : E)) = ∏ l, entry i j l)
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hinv : ∀ i, U (x i) = x i) (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2) :
    (2*p-1)*(Real.sqrt 6)^n ≤ M := by
  have hsqrt : 0 < Real.sqrt 6 := by positivity
  have hroot : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hbound (i j : Fin M) (l : Fin n) : ‖entry i j l‖ ≤ 1 / Real.sqrt 6 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa [div_pow, hroot] using bound i j l
  have h := support_of_tensor_entries P B U entry (fun _ => 1 / Real.sqrt 6)
    (fun _ => by positivity) hbound hprod x p ht hinv hP
  apply (le_div_iff₀ (pow_pos hsqrt n)).mp
  simpa [one_div, div_eq_mul_inv] using h

/-- For the eight normalized matrix-unit/Cartan colors the overlap bound is
discharged by the computed adjoint DFT, without a one-leg bound hypothesis. -/
theorem su3_color_string_support {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M n : ℕ} (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (B : OrthonormalBasis (Fin M) ℂ P) (U : E ≃ₗᵢ[ℂ] E)
    (word : Fin M → Fin n → Fin 8)
    (tensor_entries : ∀ i j, inner ℂ (B i : E) (U (B j : E)) =
      ∏ l, adjointEntry (word i l) (word j l))
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hinv : ∀ i, U (x i) = x i) (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2) :
    (2*p-1)*(Real.sqrt 6)^n ≤ M :=
  su3_support_from_fourier P B U _ (fun _ _ _ => adjointEntry_uniform_bound _ _)
    tensor_entries x p ht hinv hP

/-- The explicit SU(3) exponent also applies when each leg chooses an
independent real orthonormal Cartan pair in the matrix-unit frame. -/
theorem su3_real_cartan_string_support {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M n : ℕ} (P : Submodule ℂ E) [P.HasOrthogonalProjection]
    (B : OrthonormalBasis (Fin M) ℂ P) (U : E ≃ₗᵢ[ℂ] E)
    (word : Fin M → Fin n → FourierColor)
    (tensor_entries : ∀ i j, inner ℂ (B i : E) (U (B j : E)) =
      ∏ l, realCartanEntry (word i l) (word j l))
    (x : ι → E) (p : ℝ) (ht : ∑ i, ‖x i‖^2 = 1)
    (hinv : ∀ i, U (x i) = x i) (hP : p ≤ ∑ i, ‖P.starProjection (x i)‖^2) :
    (2*p-1)*(Real.sqrt 6)^n ≤ M :=
  su3_support_from_fourier P B U _ (fun _ _ _ => realCartanEntry_uniform_bound _ _)
    tensor_entries x p ht hinv hP

end Amplitude.ColorSupport
