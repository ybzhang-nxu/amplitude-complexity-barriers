import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Amplitude.Matching

/-- The number of chosen copies at each site. Ordinary sites have at most one
copy and twin sites at most two. Row/column degrees count the chosen copies. -/
abbrev Grid (k : ℕ) := Fin k → Fin k → ℕ

def row {k : ℕ} (s : Grid k) (i : Fin k) := ∑ j, s i j
def col {k : ℕ} (s : Grid k) (j : Fin k) := ∑ i, s i j

def perfect {k : ℕ} (s : Grid k) : Prop :=
  (∀ i, row s i = 1) ∧ (∀ j, col s j = 1)

def weight {k : ℕ} (b : ℕ) (s : Grid k) : ℕ :=
  ∑ i, ∑ j, s i j * (b ^ i.val + b ^ (k + j.val))

def target (k b : ℕ) : ℕ :=
  Nat.ofDigits b (List.replicate k 1 ++ List.replicate k 1)

private theorem digits_ofFn {k : ℕ} (b : ℕ) (d : Fin k → ℕ) :
    Nat.ofDigits b (List.ofFn d) = ∑ i, d i * b ^ i.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp [Finset.mul_sum, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem weight_digits {k : ℕ} (b : ℕ) (s : Grid k) :
    weight b s = Nat.ofDigits b (List.ofFn (row s) ++ List.ofFn (col s)) := by
  rw [Nat.ofDigits_append, List.length_ofFn, digits_ofFn, digits_ofFn]
  simp only [weight, row, col, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp [pow_add, Finset.mul_sum, Nat.mul_left_comm]

private theorem row_bd {k m : ℕ} (s : Grid k) (h : ∀ i j, s i j ≤ m) (i : Fin k) :
    row s i ≤ k*m :=
  calc
    _ ≤ ∑ _ : Fin k, m := Finset.sum_le_sum (fun j _ => h i j)
    _ = _ := by simp

private theorem col_bd {k m : ℕ} (s : Grid k) (h : ∀ i j, s i j ≤ m) (j : Fin k) :
    col s j ≤ k*m :=
  calc
    _ ≤ ∑ _ : Fin k, m := Finset.sum_le_sum (fun i _ => h i j)
    _ = _ := by simp

/-- The selected weighted legs hit the target exactly when their bipartite
multigraph has degree one at all vertices. The base bounds rule out carries. -/
theorem weight_eq_iff {k m b : ℕ} (s : Grid k) (h : ∀ i j, s i j ≤ m)
    (hb : 1 < b) (hcap : k*m < b) : weight b s = target k b ↔ perfect s := by
  rw [weight_digits]
  constructor
  · intro he
    have hd : ∀ d ∈ List.ofFn (row s) ++ List.ofFn (col s), d < b := by
      intro d hd
      rcases List.mem_append.mp hd with hr | hc
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
        exact lt_of_le_of_lt (row_bd s h i) hcap
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
        exact lt_of_le_of_lt (col_bd s h j) hcap
    have ho : ∀ d ∈ List.replicate k 1 ++ List.replicate k 1, d < b := by
      intro d hd
      simp only [List.mem_append, or_self] at hd
      simpa [(List.eq_of_mem_replicate hd)] using hb
    have e := Nat.ofDigits_inj_of_len_eq hb (by simp) hd ho he
    have hh := List.append_inj e (by simp)
    constructor
    · intro i
      have hi := congrArg (fun (l : List ℕ) => l[i.val]?) hh.1
      simpa [i.isLt] using hi
    · intro j
      have hj := congrArg (fun (l : List ℕ) => l[j.val]?) hh.2
      simpa [j.isLt] using hj
  · rintro ⟨hr, hc⟩
    simp [target, funext hr, funext hc]

theorem ordinary {k : ℕ} (hk : 0 < k) (s : Grid k) (h : ∀ i j, s i j ≤ 1) :
    weight (k+1) s = target k (k+1) ↔ perfect s :=
  weight_eq_iff s h (by omega) (by omega)

theorem twin {k : ℕ} (hk : 0 < k) (s : Grid k) (h : ∀ i j, s i j ≤ 2) :
    weight (2*k+1) s = target k (2*k+1) ↔ perfect s :=
  weight_eq_iff s h (by omega) (by omega)

private theorem one_hot {k : ℕ} (v : Fin k → ℕ) (hs : ∑ j, v j = 1) :
    ∃ j, ∀ a, v a = if j = a then 1 else 0 := by
  classical
  have h := (Finsupp.sum_eq_one_iff (Finsupp.equivFunOnFinite.symm v)).mp
    ((Finsupp.equivFunOnFinite_symm_sum v).trans hs)
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun a => ?_⟩
  simpa [Finsupp.single_apply] using congrArg (fun d : Fin k →₀ ℕ => d a) hj

/-- The degree-one condition is exactly the incidence matrix of a permutation,
including the empty grid. -/
theorem perfect_iff_permutation {k : ℕ} (s : Grid k) : perfect s ↔
    ∃ σ : Equiv.Perm (Fin k), ∀ i j, s i j = if σ i = j then 1 else 0 := by
  classical
  constructor
  · rintro ⟨hr,hc⟩
    choose f hf using fun i => one_hot (s i) (hr i)
    choose g hg using fun j => one_hot (fun i => s i j) (hc j)
    have left : Function.LeftInverse g f := by
      intro i
      have h := (hf i (f i)).symm.trans (hg (f i) i)
      by_contra hn
      simp [hn] at h
    have right : Function.RightInverse g f := by
      intro j
      have h := (hg j (g j)).symm.trans (hf (g j) j)
      by_contra hn
      simp [hn] at h
    exact ⟨⟨f,g,left,right⟩, hf⟩
  · rintro ⟨σ,hσ⟩
    constructor
    · intro i
      simp [row, hσ]
    · intro j
      simp [col, hσ, ← σ.eq_symm_apply]

end Amplitude.Matching
