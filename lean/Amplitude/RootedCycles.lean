import Amplitude.MHVCollapse
namespace Amplitude.MHV

open Finset Matrix Equiv
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private abbrev pm (σ : Perm ι) : Matrix ι ι K := σ.permMatrix K
private abbrev sub (A : Matrix ι ι K) (s : Finset ι) : Matrix s s K :=
  A.submatrix Subtype.val Subtype.val
private def rootWeight (r : ι) (s : Finset ι) : K :=
  ∏ i, if i ∈ s then (if i = r then 0 else -1) else 1

omit [Fintype ι] in
private theorem pm_entry (σ : Perm ι) (i j : ι) :
    (pm σ : Matrix ι ι K) i j = if σ i = j then 1 else 0 := by
  simp [pm, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]

omit [Fintype ι] in
private theorem det_unstable (σ : Perm ι) (s : Finset ι)
    (h : ¬ ∀ i ∈ s, σ i ∈ s) : (sub (pm σ : Matrix ι ι K) s).det = 0 := by
  classical
  push Not at h
  obtain ⟨i, hi, hσ⟩ := h
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨i,hi⟩
  intro j
  change (pm σ : Matrix ι ι K) i j = 0
  rw [pm_entry, if_neg]
  exact fun h => hσ (h ▸ j.property)

private theorem rootWeight_zero (r : ι) (s : Finset ι) (hr : r ∈ s) :
    (rootWeight r s : K) = 0 := by
  classical
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private theorem root_ind (r : ι) (σ : Perm ι) :
    (∑ s : Finset ι, rootWeight r s * (sub (pm σ : Matrix ι ι K) s).det) =
      if ∀ i, σ.SameCycle r i then 1 else 0 := by
  classical
  by_cases h : ∀ i, σ.SameCycle r i
  · rw [if_pos h]
    apply (Finset.sum_eq_single (∅ : Finset ι) ?_ (by simp)).trans
    · simp [rootWeight, Matrix.det_isEmpty]
    intro s _ hs
    by_cases hr : r ∈ s
    · simp [rootWeight_zero r s hr]
    · rw [det_unstable, mul_zero]
      intro hstable
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      obtain ⟨k,hk⟩ := (h i).symm.exists_nat_pow_eq
      have keep (q : ℕ) : (σ^q) i ∈ s := by
        induction q with
        | zero => simpa using hi
        | succ q ih => simpa [pow_succ', Perm.mul_apply] using hstable _ ih
      exact hr (hk ▸ keep k)
  · rw [if_neg h]
    let w (i : ι) : K := if i = r then 0 else -1
    have hh := weighted_principal_minors (pm σ : Matrix ι ι K) w (fun _ => 1)
    change _ = ∑ s : Finset ι, rootWeight r s * (sub (pm σ : Matrix ι ι K) s).det at hh
    rw [← hh]
    let v (i : ι) : K := if σ.SameCycle r i then 0 else 1
    have hne : v ≠ 0 := by
      push Not at h
      obtain ⟨i,hi⟩ := h
      intro hv
      have := congrFun hv i
      simp [v,hi] at this
    by_contra hn
    apply hne
    apply Matrix.eq_zero_of_mulVec_eq_zero hn
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
    ext i
    by_cases hi : i = r
    · simp [Matrix.mulVec_diagonal,v,w,hi,Perm.SameCycle.rfl]
    · by_cases hc : σ.SameCycle r i <;>
        simp [Matrix.mulVec_diagonal,v,w,hi,hc,Perm.sameCycle_apply_right]


private def glue (s : Finset ι) (a : Perm s) (b : Perm (sᶜ : Finset ι)) : Perm ι :=
  let e : (sᶜ : Finset ι) ≃ {i : ι // i ∉ s} := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)
  a.subtypeCongr (e.permCongr b)

private theorem glue_l (s : Finset ι) (a : Perm s) (b : Perm (sᶜ : Finset ι))
    (i : s) : glue s a b i = (a i : ι) := by simp [glue]
private theorem glue_r (s : Finset ι) (a : Perm s) (b : Perm (sᶜ : Finset ι))
    (j : (sᶜ : Finset ι)) : glue s a b j = (b j : ι) := by
  rw [glue, Equiv.Perm.subtypeCongr.right_apply _ _ (Finset.mem_compl.mp j.property)]
  rfl

private def wt (M : Matrix ι ι K) (σ : Perm ι) := ∏ i, M i (σ i)

private theorem glue_wt (M : Matrix ι ι K) (s : Finset ι) (a : Perm s)
    (b : Perm (sᶜ : Finset ι)) : wt M (glue s a b) = wt (sub M s) a * wt (sub M sᶜ) b := by
  calc
    _ = (∏ i : s, M i (glue s a b i)) * ∏ j : (sᶜ : Finset ι), M j (glue s a b j) := by
      let f (i : ι) := M i (glue s a b i)
      change (∏ i, f i) = (∏ i : s, f i) * ∏ j : (sᶜ : Finset ι), f j
      rw [Finset.prod_coe_sort _ f, Finset.prod_coe_sort _ f, Finset.prod_mul_prod_compl]
    _ = _ := by simp only [glue_l, glue_r, wt, sub, Matrix.submatrix_apply]

private theorem wt_perm (σ τ : Perm ι) :
    wt (pm σ : Matrix ι ι K) τ = if σ = τ then 1 else 0 := by
  classical
  by_cases h : σ = τ
  · simp [h, wt]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp (fun hn => h (Equiv.ext hn))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem det_per_expand (A : Matrix ι ι K) (s : Finset ι) :
    (sub A s).det * (sub A sᶜ).permanent =
      ∑ p : Perm s × Perm (sᶜ : Finset ι),
        ((Equiv.Perm.sign p.1 : ℤ) : K) * wt A (glue s p.1 p.2) := by
  classical
  rw [← Matrix.det_transpose (sub A s), Matrix.det_apply',
    ← Matrix.permanent_transpose (sub A sᶜ), Matrix.permanent, Fintype.sum_prod_type]
  simp_rw [glue_wt]
  simp only [Finset.sum_mul, Finset.mul_sum, wt, Matrix.transpose_apply, mul_assoc]
  rw [Finset.sum_comm]

private theorem lift_monomial (A : Matrix ι ι K) (s : Finset ι) :
    (sub A s).det * (sub A sᶜ).permanent =
      ∑ σ : Perm ι, wt A σ * ((sub (pm σ) s).det * (sub (pm σ) sᶜ).permanent) := by
  classical
  simp only [det_per_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  simp only [wt_perm, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem per_invariant (σ : Perm ι) (s : Finset ι) (h : ∀ i ∈ s, σ i ∈ s) :
    (sub (pm σ : Matrix ι ι K) s).permanent = 1 := by
  classical
  let τ : Perm s := σ.subtypePermOfFintype h
  have hm : sub (pm σ : Matrix ι ι K) s = pm τ := by
    ext i j
    change (pm σ : Matrix ι ι K) i j = (pm τ : Matrix s s K) i j
    rw [pm_entry, pm_entry]
    congr 1
    exact propext ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
  rw [hm, ← Matrix.permanent_transpose, Matrix.permanent]
  change ∑ ρ : Perm s, wt (pm τ : Matrix s s K) ρ = 1
  simp [wt_perm]

private theorem per_complement_drop (σ : Perm ι) (s : Finset ι) :
    (sub (pm σ : Matrix ι ι K) s).det * (sub (pm σ) sᶜ).permanent = (sub (pm σ) s).det := by
  classical
  by_cases hs : ∀ i ∈ s, σ i ∈ s
  · rw [per_invariant, mul_one]
    intro i hi
    apply Finset.mem_compl.mpr
    intro hσ
    have hy := Equiv.Perm.perm_symm_on_of_perm_on_finset hs hσ
    exact Finset.mem_compl.mp hi (by simpa using hy)
  · simp [det_unstable σ s hs]

/-- Each ordering counted here is one permutation cycle through the root
and every label, including the one-label case. A signed complementary
determinant and permanent sum isolates precisely these permutations. -/
theorem hamiltonian_minor_sum (A : Matrix ι ι K) (r : ι) :
    (∑ σ : Perm ι with ∀ i, σ.SameCycle r i, ∏ i, A i (σ i)) =
      ∑ L : Finset ι, (∏ i ∈ Lᶜ, (if i = r then (0 : K) else -1)) *
        (A.submatrix (Subtype.val : (Lᶜ : Finset ι) → ι) Subtype.val).det *
        (A.submatrix (Subtype.val : L → ι) Subtype.val).permanent := by
  classical
  let flip : Finset ι ≃ Finset ι := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have hweight (s : Finset ι) :
      rootWeight r s = ∏ i ∈ s, (if i = r then (0 : K) else -1) := by
    classical
    simp [rootWeight, Finset.prod_ite]
  calc
    _ = ∑ σ : Perm ι, wt A σ * (∑ s : Finset ι, rootWeight r s *
        (sub (pm σ : Matrix ι ι K) s).det) := by
      simp only [root_ind, Finset.sum_filter, mul_ite, mul_one, mul_zero, wt]
    _ = ∑ s : Finset ι, rootWeight r s *
        ((sub A s).det * (sub A sᶜ).permanent) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [lift_monomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [per_complement_drop]
      ring
    _ = _ := by
      apply Fintype.sum_equiv flip
      intro s
      change rootWeight r s * ((sub A s).det * (sub A sᶜ).permanent) =
        (∏ i ∈ (sᶜ)ᶜ, (if i = r then (0 : K) else -1)) * (sub A (sᶜ)ᶜ).det *
          (sub A sᶜ).permanent
      have heq := congrArg (fun L : Finset ι => (sub A L).det) (compl_compl s)
      rw [heq, compl_compl, hweight, mul_assoc]

/-- The full charged-edge Hamiltonian cycle sum of Proposition 3.3 equals
two determinants for independently indexed balanced color classes. -/
theorem hamiltonian_color_two_determinants {γ : Type*} [Fintype γ] [DecidableEq γ]
    {κ : γ → Type*} [∀ c, Fintype (κ c)] [∀ c, DecidableEq (κ c)]
    (r s : ι ≃ Σ c, κ c) (tag : γ ↪ ℂ) (x y : (Σ c, κ c) → ℂ) (root : ι)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ c i j, x ⟨c,i⟩ ≠ y ⟨c,j⟩) :
    let xc c (i : κ c) := x ⟨c,i⟩
    let yc c (j : κ c) := y ⟨c,j⟩
    let u c i := -(Lagrange.nodal Finset.univ (yc c)).eval (xc c i) *
      Lagrange.nodalWeight Finset.univ (xc c) i
    let v c j := (Lagrange.nodal Finset.univ (xc c)).eval (yc c j) *
      Lagrange.nodalWeight Finset.univ (yc c) j
    let A := colorCauchy (x ∘ r) (y ∘ s) (fun i => tag (r i).1) (fun j => tag (s j).1)
    (∑ σ : Perm ι with ∀ i, σ.SameCycle root i, ∏ i, A i (σ i)) =
      A.det * (Matrix.diagonal (fun i => u (r i).1 (r i).2 * v (s i).1 (s i).2) *
        A.map (fun z => z^2) + Matrix.diagonal (fun i => if i = root then 0 else -1)).det := by
  exact (hamiltonian_minor_sum _ root).trans
    (two_determinants_balanced r s tag x y _ hx hy hxy)

end Amplitude.MHV
