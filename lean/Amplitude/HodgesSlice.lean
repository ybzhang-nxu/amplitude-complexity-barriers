import Amplitude.NMHVPermanent

namespace Amplitude.NMHV
open Amplitude.Kinematics

/-- The two reference legs, the cut leg and the weighted legs on one MHV factor. -/
def sideAngles {m : ℕ} (a b : ℂ) (x : Fin m → ℂ) : Fin (3+m) → Spinor :=
  Fin.append ![![1,a], ![1,b], ![0,1]] (fun i => ![1,x i])

def sideSquares {m : ℕ} (h₀ h₁ : Spinor) (r α : ℂ) (w : Fin m → ℂ) :
    Fin (3+m) → Spinor :=
  Fin.append ![h₀,h₁,![r,α]] (fun i => ![0,-w i])

/-- With the two hard angles as references, only the cut leg contributes to
each retained diagonal. The reference square spinors and the second
component of the cut square spinor cancel before taking a determinant. -/
theorem slice_hodges_entry {m : ℕ} (a b r α : ℂ) (x w : Fin m → ℂ) (h₀ h₁ : Spinor)
    (i j : Fin m) :
    hodgesMatrix (sideAngles a b x) (sideSquares h₀ h₁ r α w) ![1,a] ![1,b]
      (Fin.natAdd 3 i) (Fin.natAdd 3 j) =
      if i = j then -(r*w i) / ((a-x i)*(b-x i)) else 0 := by
  classical
  by_cases e : i = j
  · subst j
    let l := sideAngles a b x
    let t := sideSquares h₀ h₁ r α w
    let row := Fin.natAdd 3 i
    let f := fun s => bracket (t row) (t s) * bracket (l s) ![1,a] * bracket (l s) ![1,b] /
      (bracket (l row) (l s) * bracket (l row) ![1,a] * bracket (l row) ![1,b])
    have hz : f row = 0 := by simp [f, bracket, mul_comm]
    have he : ∑ s ∈ Finset.univ.erase row, f s = ∑ s, f s := by
      rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ row), hz, add_zero]
    simp only [hodgesMatrix]
    change -(∑ s ∈ Finset.univ.erase row, f s) = _
    rw [he, Fin.sum_univ_add, Fin.sum_univ_three]
    simp [f, l, t, row, sideAngles, sideSquares, bracket, Fin.append_left, Fin.append_right,
      mul_comm, neg_div]
  · have h : Fin.natAdd 3 i ≠ Fin.natAdd 3 j := fun he => e (Fin.natAdd_injective _ _ he)
    simp [hodgesMatrix, h, e, sideSquares, bracket, Fin.append_right]

theorem slice_hodges_minor {m : ℕ} (a b r α : ℂ) (x w : Fin m → ℂ) (h₀ h₁ : Spinor) :
    ((hodgesMatrix (sideAngles a b x) (sideSquares h₀ h₁ r α w) ![1,a] ![1,b]).submatrix
        (Fin.natAdd 3) (Fin.natAdd 3)).det =
      ∏ i, -(r*w i) / ((a-x i)*(b-x i)) := by
  apply hodges_diagonal
  · intro i
    simp [Matrix.submatrix, slice_hodges_entry]
  · intro i j hij
    simp [Matrix.submatrix, slice_hodges_entry, hij]

/-- The two rational one-leg factors in the matching residue. -/
theorem left_right_hodges_factors (x w : ℂ) :
    (-((-1)*w) / (((-1)-x)*(1-x)) = w/(x^2-1)) ∧
    (-(1*w) / (((-7)-x)*(7-x)) = w/(49-x^2)) := by
  constructor
  · simp only [neg_one_mul, neg_neg]
    congr 1
    ring
  · rw [one_mul, neg_div, ← div_neg]
    congr 1
    ring

end Amplitude.NMHV
