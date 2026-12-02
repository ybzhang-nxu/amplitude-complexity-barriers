import Mathlib

namespace Amplitude.FullWeight

/-- In the sum over all external colors, simultaneous exchange is a bijection.
Symmetric and antisymmetric matching tensors consequently contract to zero. -/
theorem parity_orthogonality {ι : Type*} [Fintype ι] (swap : Equiv.Perm ι)
    (a b : ι → ℂ) (ha : ∀ i, a (swap i) = a i)
    (hb : ∀ i, b (swap i) = -b i) : ∑ i, a i * b i = 0 := by
  have h := Equiv.sum_comp swap (fun i => a i * b i)
  simp only [ha, hb, mul_neg, Finset.sum_neg_distrib] at h
  linear_combination -(1/2:ℂ) * h

/-- Equal diagonal contractions and exchange orthogonality leave precisely a
permanent in the squared site variables. -/
theorem diagonal_contraction {k : ℕ} (g : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → ℂ)
    (c : ℂ) (x : Fin k → Fin k → ℂ)
    (diag : ∀ σ, g σ σ = c) (off : ∀ σ τ, τ ≠ σ → g σ τ = 0) :
    (∑ σ, ∑ τ, g σ τ * (∏ i, x i (σ i)) * (∏ i, x i (τ i))) =
      c * ∑ σ : Equiv.Perm (Fin k), ∏ i, (x i (σ i))^2 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single σ]
  · rw [diag, Finset.prod_pow]
    ring
  · intro τ _ hτ
    simp [off σ τ hτ]
  · simp

/-- Swapping children in the row tree changes only the sign. -/
theorem bracket_swap {R : Type*} [Ring R] (a b : R) :
    b*a-a*b = -(a*b-b*a) := by abel

/-- Leaves of the complete binary tree, indexed by their left/right path. -/
def Leaf : ℕ → Type
  | 0 => PUnit
  | d+1 => Bool × Leaf d

def move : (d : ℕ) → Leaf d → Leaf d → Equiv.Perm (Leaf d)
  | 0, _, _ => Equiv.refl _
  | d+1, (a,i), (b,j) => (Equiv.swap a b).prodCongr (move d i j)

theorem move_marked (d : ℕ) (a b : Leaf d) : move d a b a = b := by
  induction d with
  | zero => cases a; cases b; rfl
  | succ d ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    change (Equiv.swap i j i, move d a b a) = (j,b)
    simp [ih]

def rowBracket {R : Type*} [Ring R] : (d : ℕ) → (Leaf d → R) → R
  | 0, f => f PUnit.unit
  | d+1, f =>
      let l := rowBracket d (fun t => f (false,t))
      let r := rowBracket d (fun t => f (true,t))
      l*r-r*l

/-- One leaf can be moved to any other by binary-tree symmetries. On the
nested Lie bracket each such relabeling has a sign independent of all colors. -/
theorem row_sign {R : Type*} [Ring R] (d : ℕ) (a b : Leaf d) :
    ∃ s : Bool, ∀ f : Leaf d → R,
      rowBracket d (f ∘ (move d a b)) = if s then -(rowBracket d f) else rowBracket d f := by
  induction d with
  | zero => exact ⟨false, fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨a,i⟩ := a
    obtain ⟨b,j⟩ := b
    obtain ⟨s,hs⟩ := ih i j
    refine ⟨a != b, fun f => ?_⟩
    have h (q : Bool) := hs (fun x => f (Equiv.swap a b q, x))
    change
      (rowBracket d ((fun x => f (Equiv.swap a b false, x)) ∘ move d i j) *
       rowBracket d ((fun x => f (Equiv.swap a b true, x)) ∘ move d i j) -
       rowBracket d ((fun x => f (Equiv.swap a b true, x)) ∘ move d i j) *
       rowBracket d ((fun x => f (Equiv.swap a b false, x)) ∘ move d i j)) = _
    rw [h false, h true]
    cases a <;> cases b <;> cases s <;> simp [rowBracket]

theorem equal_diagonal_of_relabeling {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (e : Equiv.Perm ι) (s : Bool) (h : ∀ i, b i = if s then -a (e i) else a (e i)) :
    ∑ i, b i ^ 2 = ∑ i, a i ^ 2 := by
  cases s <;> simpa [h] using Equiv.sum_comp e (fun i => a i ^ 2)

private theorem contract_square {ι π : Type*} [Fintype ι] [Fintype π]
    (t : π → ι → ℂ) (z : π → ℂ) :
    ∑ i, (∑ p, z p * t p i)^2 =
      ∑ p, ∑ q, (∑ i, t p i * t q i) * z p * z q := by
  classical
  calc
    _ = ∑ i, ∑ p, ∑ q, t p i * t q i * z p * z q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]

/-- The inclusive sum of bilinear squares reduces to an entrywise-squared
permanent once the labeled tensors have the two swap symmetries established
by the twin and row limits. -/
theorem inclusive_of_swap_laws {k : ℕ} {ι : Type*} [Fintype ι]
    (t : Equiv.Perm (Fin k) → ι → ℂ) (x : Fin k → Fin k → ℂ)
    (twins : ∀ p q, q ≠ p → ∃ e : Equiv.Perm ι,
      (∀ i, t p (e i) = t p i) ∧ (∀ i, t q (e i) = -t q i))
    (rows : ∀ p, ∃ (e : Equiv.Perm ι) (s : Bool), ∀ i,
      t p i = if s then -t 1 (e i) else t 1 (e i)) :
    (∑ i, (∑ p : Equiv.Perm (Fin k), (∏ j, x j (p j)) * t p i)^2) =
      (∑ i, (t 1 i)^2) * ∑ p : Equiv.Perm (Fin k), ∏ j, (x j (p j))^2 := by
  rw [contract_square]
  apply diagonal_contraction (fun p q => ∑ i, t p i * t q i)
  · intro p
    obtain ⟨e,s,hs⟩ := rows p
    simpa [sq] using equal_diagonal_of_relabeling (t 1) (t p) e s hs
  · intro p q h
    obtain ⟨e,hp,hq⟩ := twins p q h
    exact parity_orthogonality e (t p) (t q) hp hq

end Amplitude.FullWeight
