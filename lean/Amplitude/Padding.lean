import Mathlib

namespace Amplitude.Padding

variable {R : Type*} [CommSemiring R]

/-- Adjoin an isolated unit entry before the original rows and columns. -/
def unitBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (M i))

theorem permanent_unitBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    (unitBlock M).permanent = M.permanent := by
  classical
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  rw [Fin.sum_univ_succ]
  simp [Fin.prod_univ_succ, unitBlock, Matrix.permanent]

def extend {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    (d : ℕ) → Matrix (Fin (k+d)) (Fin (k+d)) R
  | 0 => M
  | d+1 => unitBlock (extend M d)

theorem permanent_extend {k : ℕ} (M : Matrix (Fin k) (Fin k) R) (d : ℕ) :
    (extend M d).permanent = M.permanent := by
  induction d with
  | zero => rfl
  | succ d ih => exact (permanent_unitBlock _).trans ih

/-- Every positive order pads to a power of two with less than a factor of two overhead. -/
theorem dyadic_order {k : ℕ} (hk : 0 < k) :
    k ≤ 2^(Nat.clog 2 k) ∧ 2^(Nat.clog 2 k) < 2*k := by
  refine ⟨Nat.le_pow_clog (by decide) k, ?_⟩
  cases h : Nat.clog 2 k with
  | zero => simp; omega
  | succ d =>
    have hlt : d < Nat.clog 2 k := by omega
    have small := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    rw [pow_succ]
    omega

end Amplitude.Padding
