import Amplitude.PhysicsKernel

namespace Amplitude.OddMultiplicity
open Amplitude.Kinematics

abbrev Momentum := Matrix (Fin 2) (Fin 2) ℂ

def outer (l r : Spinor) : Momentum := fun a b => l a * r b

noncomputable def halfScale : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma halfScale_sq : halfScale^2 = 1/2 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by rw [div_pow,h]; norm_num
  rw [halfScale, ← Complex.ofReal_pow, hs]
  norm_num

/-- One daughter spinor. Use s=1 and s=-1, and reciprocal phases on
square spinors. The formulas are polynomial in the deformation t. -/
noncomputable def daughter (l m : Spinor) (s t ω : ℂ) : Spinor :=
  fun a => halfScale * (l a+s*t*ω*m a)

noncomputable def pair (l r m u : Spinor) (t ω : ℂ) : Momentum :=
  outer (daughter l m 1 t ω) (daughter r u 1 t ω⁻¹) +
  outer (daughter l m (-1) t ω) (daughter r u (-1) t ω⁻¹)

/-- The equality holds for each of the two charts, and for every nonzero phase. -/
theorem daughters_sum (l r m u : Spinor) (t ω : ℂ) (hω : ω ≠ 0) :
    pair l r m u t ω = outer l r + t^2 • outer m u := by
  ext a b
  change _ + _ = l a*r b + t^2*(m a*u b)
  simp only [outer,daughter]
  calc
    _ = halfScale^2 * (2*l a*r b + 2*t^2*(ω*ω⁻¹)*m a*u b) := by ring
    _ = _ := by rw [halfScale_sq,mul_inv_cancel₀ hω]; ring

theorem conserve_with_spectator (l r m u : Spinor) (t ω : ℂ) (hω : ω ≠ 0) :
    pair l r m u t ω + outer m ((1-t^2) • u) = outer l r + outer m u := by
  rw [daughters_sum _ _ _ _ _ _ hω]
  ext a b
  change (l a*r b+t^2*(m a*u b))+m a*((1-t^2)*u b)=_
  change _= l a*r b + m a*u b
  ring

theorem det_scaling (l r m u : Spinor) (t ω : ℂ) (hω : ω ≠ 0) :
    (pair l r m u t ω).det = t^2*(outer l r+outer m u).det := by
  rw [daughters_sum _ _ _ _ _ _ hω]
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,outer]
  ring

/-- Twice the polarization of the spinor-matrix determinant. -/
def polar (A B : Momentum) := A 0 0 * B 1 1 + B 0 0 * A 1 1 -
  A 0 1 * B 1 0 - B 0 1 * A 1 0

def vReal (l r m u : Spinor) := outer m r + outer l u
noncomputable def vImag (l r m u : Spinor) := Complex.I • (outer m r - outer l u)

/-- The two azimuths give equal, mutually orthogonal transverse vectors.
Their common Minkowski square is the negative of the parent/spectator invariant. -/
theorem transverse_quadrature (l r m u : Spinor) :
    let a := vReal l r m u
    let b := vImag l r m u
    polar a b=0 ∧ a.det = -(outer l r + outer m u).det ∧ b.det=a.det ∧
      polar a (outer l r)=0 ∧ polar a (outer m u)=0 ∧
      polar b (outer l r)=0 ∧ polar b (outer m u)=0 := by
  dsimp only
  simp only [vReal,vImag,polar,outer,Matrix.det_fin_two,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  refine ⟨by ring,by ring,?_,by ring,by ring,by ring,by ring⟩
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem quadrature_dyads (v w : Momentum) (a b c d : Fin 2) :
    ((v + w) a b*(v + w) c d +
      (Complex.I • (v-w)) a b * (Complex.I • (v-w)) c d)/2 =
      v a b*w c d + w a b*v c d := by
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- In the orthonormal transverse frame defined by the two azimuths, averaging
their normalized dyads gives I/2. At z=1/2 this yields (9/2) C_A times I. -/
theorem averaged_splitting (ca : ℝ) :
    let p : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
    let q : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;0,1]
    (1/2:ℝ) • ((2*ca) • ((2:ℝ) • 1 + (1/2:ℝ) • p) +
      (2*ca) • ((2:ℝ) • 1 + (1/2:ℝ) • q)) = (9/2*ca) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Amplitude.OddMultiplicity
