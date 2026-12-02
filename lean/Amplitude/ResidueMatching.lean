import Amplitude.BaseBMatching
import Amplitude.PhysicsKernel

namespace Amplitude.ResidueMatching
open Amplitude.Matching

abbrev Bits (k : ℕ) := Fin k → Fin k → Bool
def counts {k : ℕ} (s : Bits k) : Grid k := fun i j => (s i j).toNat
abbrev Cuts (k : ℕ) := {s : Bits k // weight (k+1) (counts s) = target k (k+1)}

private theorem hits {k : ℕ} (hk : 0 < k) (s : Bits k) :
    weight (k+1) (counts s) = target k (k+1) ↔ perfect (counts s) := by
  apply weight_eq_iff (m := 1)
  · intro i j
    cases h : s i j <;> simp [counts, h]
  · omega
  · omega

def graph {k : ℕ} (σ : Equiv.Perm (Fin k)) : Bits k := fun i j => decide (σ i = j)

private theorem graph_count {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    counts (graph σ) i j = if σ i = j then 1 else 0 := by
  by_cases e : σ i = j <;> simp [counts,graph,e]

/-- A bijection with the actual finite set of weighted leg subsets. -/
noncomputable def matchCuts {k : ℕ} (hk : 0 < k) : Equiv.Perm (Fin k) ≃ Cuts k := by
  let g : Equiv.Perm (Fin k) → Cuts k := fun σ =>
    ⟨graph σ, (hits hk _).2 ((perfect_iff_permutation _).2 ⟨σ, graph_count σ⟩)⟩
  apply Equiv.ofBijective g
  constructor
  · intro σ τ h
    apply Equiv.ext
    intro i
    have hh := congrArg (fun s : Cuts k => s.1 i (τ i)) h
    simpa [g,graph] using hh
  · intro s
    obtain ⟨σ,hσ⟩ := (perfect_iff_permutation _).1 ((hits hk _).1 s.property)
    refine ⟨σ, Subtype.ext ?_⟩
    funext i j
    have he := hσ i j
    by_cases h : σ i = j <;> cases hv : s.val i j <;>
       simp_all [g,graph,counts]

theorem matchCuts_apply {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    ((matchCuts hk σ).val) = graph σ := rfl

/-- A sum of factored isolated residues: right factors can be stripped from
every site; what remains is the permanent in the independent left/right ratios. -/
theorem matching_residue {k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R]
    (right ratio : Fin k → Fin k → R) :
    (∑ s : Cuts k, ∏ i, ∏ j, if s.1 i j then right i j * ratio i j else right i j)
    = (∏ i, ∏ j, right i j) * ∑ σ : Equiv.Perm (Fin k), ∏ i, ratio i (σ i) := by
  classical
  rw [← Equiv.sum_comp (matchCuts hk), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [matchCuts_apply, graph, decide_eq_true_eq]
  have row (i : Fin k) :
      (∏ j, if σ i = j then right i j * ratio i j else right i j) =
      (∏ j, right i j) * ratio i (σ i) := by
    have expand (j : Fin k) : (if σ i = j then right i j * ratio i j else right i j) =
        right i j * (if σ i = j then ratio i j else 1) := by
      split <;> simp_all
    simp_rw [expand]
    rw [Finset.prod_mul_distrib]
    simp [eq_comm]
  simp_rw [row]
  exact Finset.prod_mul_distrib

open Amplitude.Kinematics

/-- At an incompatible family of matching cuts, separate left and right MHV
product formulas imply an actual Laurent residue proportional to the permanent. -/
theorem factorized_residue {k : ℕ} (hk : 0 < k) (f : MatchingFactorization (Cuts k))
    (L R : Fin k → Fin k → ℂ) (hR : ∀ i j, R i j ≠ 0) (γ l r : ℂ)
    (slopes : ∀ s, f.inverseSlopes s = γ)
    (left : ∀ s : Cuts k, f.leftMHV s = l * ∏ i, ∏ j, if s.1 i j then L i j else 1)
    (right : ∀ s : Cuts k, f.rightMHV s = r * ∏ i, ∏ j, if s.1 i j then 1 else R i j) :
    f.tree.coeff (-1) = (γ*l*r * ∏ i, ∏ j, R i j) *
      ∑ σ : Equiv.Perm (Fin k), ∏ i, L i (σ i) / R i (σ i) := by
  classical
  let y := fun i j => L i j / R i j
  have prod (s : Cuts k) :
      (∏ i, ∏ j, if s.1 i j then L i j else 1) *
      (∏ i, ∏ j, if s.1 i j then 1 else R i j) =
      ∏ i, ∏ j, if s.1 i j then R i j * y i j else R i j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases h : s.1 i j <;> simp [y]
    field_simp [hR i j]
  calc
    _ = ∑ s : Cuts k, γ*l*r * (∏ i, ∏ j, if s.1 i j then R i j * y i j else R i j) := by
      rw [f.residue]
      apply Finset.sum_congr rfl
      intro s _
      rw [slopes, left, right, ← prod]
      ring
    _ = _ := by rw [← Finset.mul_sum, matching_residue hk R y, ← mul_assoc]

end Amplitude.ResidueMatching
