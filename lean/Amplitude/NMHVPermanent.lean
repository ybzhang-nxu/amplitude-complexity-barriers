import Amplitude.PhysicsKernel
import Mathlib

namespace Amplitude.NMHV

/-- The Möbius inverse used to make each gluon entry independent. -/
theorem gluon_substitution {K : Type*} [Field K] [CharZero K]
    (y : K) (hy : y + 1 ≠ 0) :
    (let x := -(7 + y) / (1 + y); -(x + 7) / (x + 1) = y) := by
  dsimp
  have h1 : 1 + y ≠ 0 := by simpa [add_comm] using hy
  have h2 : -(7+y)/(1+y)+1 ≠ 0 := by
    intro h
    field_simp [h1] at h
    exfalso
    have six : (6:K) = 0 := by linear_combination -h
    exact (by norm_num : (6:K) ≠ 0) six
  field_simp [h1, h2]
  ring

/-- Multiplying out the gravity substitution makes the first-order term and
the entire remainder explicit, uniformly in the matrix entry. -/
theorem gravity_numerator {K : Type*} [CommRing K] (t y : K) :
    49 - (7+t*y)^2 = t * (-14*y - t*y^2) := by ring

theorem gravity_linear_factor {K : Type*} [Field K] [CharZero K] (y : K) :
    (-14*y)/(7^2-1) = (-7/24)*y := by ring

/-- The first column of the sum of the four hard momenta, in order 1,3,2,n. -/
theorem hard_first_column :
    ((-1/2:ℚ)+1/2+1/14-1/14 = 0) ∧
    ((-1:ℚ)*(-1/2)+1*(1/2)+(-7)*(1/14)+7*(-1/14) = 0) := by norm_num

theorem matching_cut {K : Type*} [CommRing K] (target e weight second : K) :
    0 * second - 1 * (target + e - weight) = weight - target - e := by ring

/-- Both components of the second column of the four hard momenta cancel
the weighted null legs. W is the total weight, M its first angular moment. -/
theorem second_column {K : Type*} [Field K] [CharZero K] (W M T : K) :
    let l := (7*(W-T)-M)/14
    let r := (7*(W-T)+M)/14
    (T/2 + T/2 + l+r - W = 0) ∧
    ((-1)*(T/2) + T/2 + (-7)*l + 7*r - M = 0) := by
  dsimp
  constructor <;> ring

def det2 {K : Type*} [CommRing K] (a b c d : K) := a*d-b*c

/-- Substituting the hard spinors of each two-against-two channel into det P.
V is the selected weight, D and E are the total and selected displacements
from angular slope 5. -/
theorem channel_determinants {K : Type*} [Field K] [CharZero K] (W V D E T : K) :
    let t₂ := (7*(W-T)-(5*W+D))/14
    (det2 (-1/2+1/14) (T/2+t₂-V) ((-1)*(-1/2)+(-7)*(1/14))
        ((-1)*(T/2)+(-7)*t₂-(5*V+E)) =
      (3*W-9*T+15*V)/7 - 3/7*(D/2-E)) ∧
    (det2 (1/2+1/14) (T/2+t₂-V) (1/2+(-7)*(1/14))
        (T/2+(-7)*t₂-(5*V+E)) =
      (-4*W+16*T-20*V)/7 + 4/7*(D/2-E)) := by
  dsimp [det2]
  constructor <;> ring

/-- Angular box 0 ≤ δᵢ ≤ 1/100 and dummy weight 10(T+1) separate the
two unwanted hard channels. The assumptions on D,E follow by summation. -/
theorem channel_signs (W V D E T e : ℝ) (hW : 10*(T+1) ≤ W)
    (hT : 0 ≤ T) (hV : 0 ≤ V) (hD : D ≤ W/100) (hE : 0 ≤ E)
    (hdev : -1/4 ≤ e ∧ e ≤ 1/4) :
    W/4 < (3*W-9*(T+e)+15*V)/7 - (3/7)*(D/2-E) ∧
    (-4*W+16*(T+e)-20*V)/7 + (4/7)*(D/2-E) < -W/4 := by
  constructor <;> linarith [hdev.1, hdev.2]

/-- A Hodges minor with no off-diagonal entries is the product of its
single-leg factors. -/
theorem hodges_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Matrix ι ι ℂ)
    (d : ι → ℂ) (diag : ∀ i, m i i = d i) (off : ∀ i j, i ≠ j → m i j = 0) :
    m.det = ∏ i, d i := by
  have h : m = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diag]
    · simp [Matrix.diagonal, h, off i j h]
  rw [h, Matrix.det_diagonal]

open Amplitude.Kinematics

def angleSlice {m : ℕ} (x : Fin m → ℂ) : Fin (4+m) → Spinor :=
  Fin.append ![![1,-1], ![1,1], ![1,-7], ![1,7]] (fun i => ![1,x i])

noncomputable def squareSlice {m : ℕ} (x w : Fin m → ℂ) (T : ℂ) :
    Fin (4+m) → Spinor :=
  let W := ∑ i, w i
  let M := ∑ i, x i * w i
  Fin.append ![![-1/2,T/2], ![1/2,T/2], ![1/14,(7*(W-T)-M)/14],
    ![-1/14,(7*(W-T)+M)/14]] (fun i => ![0,-w i])

/-- The complete spinor table belongs to X for arbitrary complex weights,
slopes and transverse target, before taking any residue. -/
theorem conserved_table {m : ℕ} (x w : Fin m → ℂ) (T : ℂ) :
    (angleSlice x, squareSlice x w T) ∈ X (4+m) := by
  intro a b
  rw [Fin.sum_univ_add]
  simp only [angleSlice, squareSlice, Fin.append_left, Fin.append_right, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp [Finset.sum_neg_distrib] <;> ring

theorem pure_site_square_bracket {m : ℕ} (x w : Fin m → ℂ) (T : ℂ) (i j : Fin m) :
    bracket (squareSlice x w T (Fin.natAdd 4 i)) (squareSlice x w T (Fin.natAdd 4 j)) = 0 := by
  simp [squareSlice, Fin.append_right, bracket]

end Amplitude.NMHV
