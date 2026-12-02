import Amplitude.PhysicsKernel

namespace Amplitude.MHV

/-- Ward insertion into a Parke–Taylor denominator, before summing positions. -/
theorem insertion {K : Type*} [Field K] (a b x : K) (ha : x ≠ a) (hb : x ≠ b) :
    (b-a) / ((x-a)*(b-x)) = 1/(x-a) - 1/(x-b) := by
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb, sub_ne_zero.mpr hb.symm]
  ring

theorem telescoping {K : Type*} [Field K] (x : K) (z : ℕ → K) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/(x-z j)-1/(x-z (j+1)))) =
      1/(x-z 0)-1/(x-z n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The two charged endpoints supply the opposite Cartan eigenvalues. -/
theorem cartan_factor {K : Type*} [Field K] (a b x : K) (ha : x ≠ a) (hb : x ≠ b) :
    2/(x-b)-2/(x-a) = 2*(b-a)/((x-a)*(x-b)) := by
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb]
  ring


variable {K : Type*} [Field K]

/-- Reciprocal Parke–Taylor edge product on an open path with fixed endpoints. -/
def path (a b : K) : List K → K
  | [] => (b-a)⁻¹
  | z :: zs => (z-a)⁻¹ * path z b zs

private theorem edge (a b x : K) (hab : a ≠ b) (ha : x ≠ a) (hb : x ≠ b) :
    (x-a)⁻¹ * (b-x)⁻¹ = (b-a)⁻¹ * (1/(x-a) - 1/(x-b)) := by
  field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr ha, sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hb.symm]
  ring

/-- Insert a new label in every gap of an actual path and sum its reciprocal edge products. -/
theorem sum_insertions (a b x : K) (zs : List K) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hx : x ∉ zs) (ha : a ∉ zs) (hb : b ∉ zs) (hd : zs.Nodup) :
    ((List.permutations'Aux x zs).map (path a b)).sum =
      path a b zs * (1/(x-a) - 1/(x-b)) := by
  induction zs generalizing a with
  | nil => simpa [List.permutations'Aux, path] using edge a b x hab hxa hxb
  | cons z zs ih =>
    simp only [List.mem_cons, not_or] at hx ha hb
    obtain ⟨hz, hd'⟩ := List.nodup_cons.mp hd
    simp only [List.permutations'Aux.eq_2, List.map_cons, List.map_map, List.sum_cons]
    change (x-a)⁻¹ * ((z-x)⁻¹ * path z b zs) +
      ((List.permutations'Aux x zs).map (fun l => (z-a)⁻¹ * path z b l)).sum = _
    rw [List.sum_map_mul_left, ih z (Ne.symm hb.1) hx.1 hx.2 hz hb.2 hd']
    rw [← mul_assoc, edge a z x ha.1 hxa hx.1]
    simp only [path]
    ring

/-- Sum over all orders of the intermediate labels on this arc. -/
def pathSum (a b : K) (zs : List K) : K := (zs.permutations'.map (path a b)).sum

private theorem sum_fibers {α β : Type*} (xs : List α) (g : α → List β) (f : β → K) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem pathSum_cons (a b x : K) (zs : List K) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hx : x ∉ zs) (ha : a ∉ zs) (hb : b ∉ zs) (hd : zs.Nodup) :
    pathSum a b (x::zs) = pathSum a b zs * (1/(x-a) - 1/(x-b)) := by
  unfold pathSum
  rw [List.permutations'.eq_2, sum_fibers]
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro l hl
  have h := List.mem_permutations'.mp hl
  exact sum_insertions a b x l hab hxa hxb (fun h' => hx (h.mem_iff.mp h'))
    (fun h' => ha (h.mem_iff.mp h')) (fun h' => hb (h.mem_iff.mp h')) (h.nodup_iff.mpr hd)

/-- Full rooted two-root color sum in affine variables. The list is split
between the E→F and F→E arcs in every possible way; each arc independently
sums every ordering. Every Cartan leg on the first arc has eigenvalue −1. -/
def rootSum (a b : K) : List K → List K → List K → K
  | [], l, r => (-1 : K)^l.length * pathSum a b l * pathSum b a r
  | x::xs, l, r => rootSum a b xs (x::l) r + rootSum a b xs l (x::r)

private theorem rootSum_factor (a b : K) (xs l r : List K) (hab : a ≠ b)
    (h : (xs ++ l ++ r).Nodup) (ha : a ∉ xs ++ l ++ r) (hb : b ∉ xs ++ l ++ r) :
    rootSum a b xs l r =
      ((-1 : K)^l.length * pathSum a b l * pathSum b a r) *
      (xs.map fun x => (2/(x-b)-2/(x-a))).prod := by
  induction xs generalizing l r with
  | nil => simp [rootSum]
  | cons x xs ih =>
    have hlp : (xs ++ (x::l) ++ r).Perm ((x::xs) ++ l ++ r) :=
      (List.perm_middle (a := x) (l₁ := xs) (l₂ := l)).append_right r
    have hrp : (xs ++ l ++ x::r).Perm ((x::xs) ++ l ++ r) := by
      simpa using List.perm_middle (a := x) (l₁ := xs ++ l) (l₂ := r)
    rw [rootSum, ih (x::l) r (hlp.nodup_iff.mpr h)
        (fun v => ha (hlp.mem_iff.mp v)) (fun v => hb (hlp.mem_iff.mp v)),
      ih l (x::r) (hrp.nodup_iff.mpr h)
        (fun v => ha (hrp.mem_iff.mp v)) (fun v => hb (hrp.mem_iff.mp v))]
    have h' : x ∉ xs ++ l ++ r ∧ (xs ++ l ++ r).Nodup := List.nodup_cons.mp h
    simp only [List.mem_append, not_or] at h'
    simp only [List.mem_append, List.mem_cons, not_or] at ha hb
    have hl : l.Nodup := ((List.Nodup.of_append_left h'.2).of_append_right)
    have hr : r.Nodup := h'.2.of_append_right
    rw [pathSum_cons a b x l hab (Ne.symm ha.1.1.1) (Ne.symm hb.1.1.1) h'.1.1.2 ha.1.2 hb.1.2 hl,
      pathSum_cons b a x r hab.symm (Ne.symm hb.1.1.1) (Ne.symm ha.1.1.1) h'.1.2 hb.2 ha.2 hr]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    ring

/-- Equation (3) in affine spinors, for arbitrary multiplicity. The left
side explicitly sums every partition between the two charged endpoints and
all permutations on each arc. -/
theorem two_root_product (a b : K) (xs : List K) (hab : a ≠ b) (ha : a ∉ xs)
    (hb : b ∉ xs) (hd : xs.Nodup) :
    rootSum a b xs [] [] =
      -(b-a)⁻¹ ^ 2 * (xs.map fun x => 2 * (b-a) / ((x-a)*(x-b))).prod := by
  rw [rootSum_factor a b xs [] [] hab (by simpa using hd) (by simpa using ha) (by simpa using hb)]
  have hm : xs.map (fun x => 2/(x-b)-2/(x-a)) =
      xs.map (fun x => 2 * (b-a) / ((x-a)*(x-b))) := by
    apply List.map_congr_left
    intro x hx
    exact cartan_factor a b x (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))
  rw [hm]
  simp only [List.length_nil, pow_zero, pathSum, List.permutations'.eq_1, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, path, one_mul]
  rw [show a-b = -(b-a) by ring, inv_neg]
  ring



/-- Affine-chart spinor with its scale restored. -/
def scaledNode (p : ℂ × ℂ) : Kinematics.Spinor := ![p.1, p.1 * p.2]

theorem bracket_scaled (p q : ℂ × ℂ) :
    Kinematics.bracket (scaledNode p) (scaledNode q) = p.1 * q.1 * (q.2-p.2) := by
  simp [Kinematics.bracket, scaledNode]
  ring

/-- Homogeneous spinor form of Eq. (3). The numerator here can be
specialized to the bracket of any chosen pair of negative-helicity legs. -/
theorem two_root_spinor_product (p q : ℂ × ℂ) (negBracket : ℂ) (labels : List (ℂ × ℂ))
    (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (hsc : ∀ l ∈ labels, l.1 ≠ 0)
    (hab : p.2 ≠ q.2) (ha : p.2 ∉ labels.map Prod.snd) (hb : q.2 ∉ labels.map Prod.snd)
    (hd : (labels.map Prod.snd).Nodup) :
    negBracket^4 / (p.1*q.1)^2 * rootSum p.2 q.2 (labels.map Prod.snd) [] [] *
      (labels.map fun l => l.1⁻¹ ^ 2).prod =
    -negBracket^4 / (Kinematics.bracket (scaledNode p) (scaledNode q))^2 *
      (labels.map fun l => 2 * Kinematics.bracket (scaledNode p) (scaledNode q) /
        (Kinematics.bracket (scaledNode p) (scaledNode l) *
         Kinematics.bracket (scaledNode q) (scaledNode l))).prod := by
  let f (l : ℂ × ℂ) := 2*(q.2-p.2)/((l.2-p.2)*(l.2-q.2))
  let g (l : ℂ × ℂ) := l.1⁻¹ ^ 2
  simp only [bracket_scaled]
  have factor : labels.map (fun l => 2*(p.1*q.1*(q.2-p.2)) /
        ((p.1*l.1*(l.2-p.2)) * (q.1*l.1*(l.2-q.2)))) =
      labels.map (fun l => f l * g l) := by
    apply List.map_congr_left
    intro l hl
    have hla : l.2 ≠ p.2 := fun e => ha (e ▸ List.mem_map_of_mem hl)
    have hlb : l.2 ≠ q.2 := fun e => hb (e ▸ List.mem_map_of_mem hl)
    dsimp [f, g]
    field_simp [hp, hq, hsc l hl, sub_ne_zero.mpr hla, sub_ne_zero.mpr hlb]
  rw [factor, List.prod_map_mul, two_root_product _ _ _ hab ha hb hd, List.map_map]
  change negBracket^4 / (p.1*q.1)^2 * (-(q.2-p.2)⁻¹ ^ 2 * (labels.map f).prod) *
      (labels.map g).prod = -negBracket^4 / (p.1*q.1*(q.2-p.2))^2 *
      ((labels.map f).prod * (labels.map g).prod)
  field_simp [hp, hq, sub_ne_zero.mpr hab.symm]

section Determinants
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Trace of the color word with m diagonal legs between the charged
edges and n after them. The E,F,H assignment supplies the sign in rootSum. -/
theorem two_root_trace (a b : ι) (w : ι → K) (m n : ℕ) :
    (Matrix.single a b (1:K) * (Matrix.diagonal w)^m *
      Matrix.single b a 1 * (Matrix.diagonal w)^n).trace = (w b)^m * (w a)^n := by
  simp [Matrix.single_mul_mul_single, Matrix.trace_single_mul, Matrix.diagonal_pow]

/-- Exact principal-minor expansion. Set d to −1 off the root and 0 at
the root. Then only the subsets containing the root can contribute. -/
theorem weighted_principal_minors (M : Matrix ι ι K) (w d : ι → K) :
    (Matrix.diagonal w * M + Matrix.diagonal d).det =
    ∑ s : Finset ι, (∏ i, if i ∈ s then w i else d i) *
      (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  let D := (Matrix.detRowAlternating : (ι → K) [⋀^ι]→ₗ[K] K)
  change D _ = _
  have scale : (fun i => (Matrix.diagonal w * M + Matrix.diagonal d) i) =
      (fun i => w i • M.row i) + (fun i => d i • (1 : Matrix ι ι K).row i) := by
    funext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply, Matrix.row, Pi.add_apply]
  calc
   _ = D ((fun i => w i • M.row i) + (fun i => d i • (1 : Matrix ι ι K).row i)) :=
     congrArg D scale
   _ = _ := ?_
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have piece : s.piecewise (fun i => w i • M.row i)
        (fun i => d i • (1 : Matrix ι ι K).row i) =
      fun i => (if i ∈ s then w i else d i) •
        s.piecewise M.row (1 : Matrix ι ι K).row i := by
    funext i
    by_cases h : i ∈ s <;> simp [Finset.piecewise, h]
  rw [piece, D.map_smul_univ]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det M s

/-- Cauchy block for disjoint row and column node sets after labeling both by ι. -/
def cauchy (x y : ι → K) : Matrix ι ι K := fun i j => (y j - x i)⁻¹

private noncomputable def transfer (x y : ι → K) : Matrix ι ι K :=
  fun i j => (Lagrange.basis Finset.univ y j).eval (x i)

private theorem transfer_comp (x y : ι → K) (hx : Function.Injective x)
    (hy : Function.Injective y) : transfer x y * transfer y x = 1 := by
  classical
  ext i q
  let f := Lagrange.basis Finset.univ x q
  have hf : f.degree < (Finset.univ : Finset ι).card := by
    rw [Lagrange.degree_basis (i := q) hx.injOn (Finset.mem_univ q)]
    norm_cast
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨q, Finset.mem_univ q⟩) (by decide)
  have hh := congrArg (Polynomial.eval (x i)) (Lagrange.eq_interpolate hy.injOn hf)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hh
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hh
  change (∑ j, transfer x y i j * transfer y x j q) = _
  calc
    _ = f.eval (x i) := by
      simpa [transfer, f, mul_comm] using hh.symm
    _ = _ := by
      by_cases he : q = i
      · subst q; simp [f, Lagrange.eval_basis_self hx.injOn]
      · simp [f, Lagrange.eval_basis_of_ne he (Finset.mem_univ i), Ne.symm he]

/-- Exact Cauchy inverse-transpose identity for all block sizes. Barycentric
weights are the reciprocal nodal derivatives. Both node sets can be arbitrary
injective maps to the field provided their images are disjoint. -/
theorem cauchy_unit_and_inverse (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    IsUnit (cauchy x y).det ∧ (cauchy x y)⁻¹.transpose =
      Matrix.diagonal (fun i => -(Lagrange.nodal Finset.univ y).eval (x i) *
        Lagrange.nodalWeight Finset.univ x i) * cauchy x y *
      Matrix.diagonal (fun j => (Lagrange.nodal Finset.univ x).eval (y j) *
        Lagrange.nodalWeight Finset.univ y j) := by
  classical
  let Q i := (Lagrange.nodal Finset.univ y).eval (x i)
  let P j := (Lagrange.nodal Finset.univ x).eval (y j)
  let u i := Lagrange.nodalWeight Finset.univ x i
  let v j := Lagrange.nodalWeight Finset.univ y j
  let C := cauchy x y
  let D : Matrix ι ι K := fun j i => v j * transfer y x j i * (-Q i)
  have hu i : Q i ≠ 0 := by
    simp only [Q, Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hxy i j)
  have ha i j : transfer x y i j = - Q i * (v j * C i j) := by
    rw [transfer, Lagrange.eval_basis_not_at_node (Finset.mem_univ j) (hxy i j)]
    simp only [Q, v, C, cauchy]
    rw [show x i - y j = -(y j - x i) by ring, inv_neg]
    ring
  have hD : C * D = 1 := by
    ext i q
    have hprod : (C * D) i q * (-Q i) = (transfer x y * transfer y x) i q * (-Q q) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [ha]
      change _ * (v j * transfer y x j q * -Q q) * -Q i = _
      ring
    rw [transfer_comp x y hx hy] at hprod
    apply mul_right_cancel₀ (neg_ne_zero.mpr (hu i))
    rw [hprod]
    by_cases he : i = q <;> simp [Matrix.one_apply, he]
  refine ⟨?_, ?_⟩
  · have hdet := congrArg Matrix.det hD
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_of_mul_isUnit_left (hdet ▸ isUnit_one)
  rw [Matrix.inv_eq_right_inv hD]
  ext i j
  change v j * transfer y x j i * -Q i = _
  rw [transfer, Lagrange.eval_basis_not_at_node (Finset.mem_univ i) (Ne.symm (hxy i j))]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Q, v, cauchy]
  ring


theorem cauchy_inverse (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    (cauchy x y)⁻¹.transpose =
      Matrix.diagonal (fun i => -(Lagrange.nodal Finset.univ y).eval (x i) *
        Lagrange.nodalWeight Finset.univ x i) * cauchy x y *
      Matrix.diagonal (fun j => (Lagrange.nodal Finset.univ x).eval (y j) *
        Lagrange.nodalWeight Finset.univ y j) :=
  (cauchy_unit_and_inverse x y hx hy hxy).2

/-- Jacobi's complementary principal minor identity. Multiplying the
row-selected inverse by M interchanges the identity rows and M rows. -/
theorem complementary_minor (M : Matrix ι ι K) (h : IsUnit M.det) (s : Finset ι) :
    (M.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det =
      M.det * (M⁻¹.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  classical
  let unitRows (A : Matrix ι ι K) (t : Finset ι) : Matrix ι ι K :=
    Matrix.of (t.piecewise A.row (1 : Matrix ι ι K).row)
  have hm : unitRows M⁻¹ s * M = unitRows M sᶜ := by
    ext i j
    by_cases hi : i ∈ s
    · have hv := congrArg (fun A : Matrix ι ι K => A i j) (Matrix.nonsing_inv_mul M h)
      simpa [Matrix.mul_apply, unitRows, Finset.piecewise, hi, Matrix.row] using hv
    · simp [Matrix.mul_apply, unitRows, Finset.piecewise, hi, Matrix.row, Matrix.one_apply]
  have d := congrArg Matrix.det hm
  rw [Matrix.det_mul] at d
  dsimp only [unitRows] at d
  rw [Matrix.det_piecewise_one_eq_submatrix_det, Matrix.det_piecewise_one_eq_submatrix_det] at d
  exact d.symm.trans (mul_comm _ _)


/-- The determinant–permanent minor sum of S2 after Cauchy inversion.
The classical Borchardt identity is an explicit premise for the balanced
principal submatrices (both sides vanish on the unbalanced submatrices).
Taking d to be zero at the root and −1 elsewhere gives the rooted sum. -/
theorem two_determinant_assembly (M : Matrix ι ι K) (u v d : ι → K) (h : IsUnit M.det)
    (hInv : M⁻¹.transpose = Matrix.diagonal u * M * Matrix.diagonal v)
    (hB : ∀ s : Finset ι, let m := M.submatrix (Subtype.val : s → ι) Subtype.val
      m.det * m.permanent = (m.map (fun x => x^2)).det) :
    (∑ s : Finset ι, (∏ i ∈ sᶜ, d i) *
       (M.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det *
       (M.submatrix (Subtype.val : s → ι) Subtype.val).permanent) =
      M.det * (Matrix.diagonal (fun i => u i * v i) * M.map (fun x => x^2) +
        Matrix.diagonal d).det := by
  classical
  rw [weighted_principal_minors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let m : Matrix s s K := M.submatrix (Subtype.val : s → ι) Subtype.val
  have hsub : M⁻¹.transpose.submatrix (Subtype.val : s → ι) Subtype.val =
      Matrix.diagonal (fun i : s => u i) * m * Matrix.diagonal (fun i : s => v i) := by
    rw [hInv]
    ext i j
    simp [m, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hmi : (M⁻¹.submatrix (Subtype.val : s → ι) Subtype.val).det =
      ((∏ i ∈ s, u i * v i) * m.det) := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, hsub, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_coe_sort, Finset.prod_coe_sort,
      Finset.prod_mul_distrib]
    ring
  have hw : (∏ i, if i ∈ s then u i * v i else d i) =
      (∏ i ∈ s, u i * v i) * ∏ i ∈ sᶜ, d i := by
    rw [Finset.prod_ite]
    congr 1 <;> congr 1 <;> ext i <;> simp
  rw [complementary_minor M h s, hmi, hw]
  change _ * (_ * (_ * m.det)) * m.permanent =
    _ * ((_ * _) * ((m.map (fun x => x^2)).det))
  rw [← hB s]
  ring

omit [Fintype ι] in
/-- The signed choices of cycles disjoint from the distinguished cycle
cancel exactly when the cover has an additional cycle. -/
theorem rooted_cycle_cancellation (otherCycles : Finset ι) :
    (∑ s ∈ otherCycles.powerset, (-1 : ℤ)^s.card) =
      if otherCycles = ∅ then 1 else 0 := Finset.sum_powerset_neg_one_pow_card

end Determinants

open Finset
open Polynomial

section Borchardt
variable {K : Type*} [Field K] {n : ℕ}

private def tailRow (i : Fin (n+1)) (a : Fin n) : Fin (n+1) := Equiv.swap 0 i a.succ
private def minor (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K := M.submatrix (tailRow i) Fin.succ
private def colSign (i : Fin (n+1)) : K := if i = 0 then 1 else -1

private theorem per_col (M : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    M.permanent = ∑ i, M i 0 * (minor M i).permanent := by
  classical
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.permanent, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Fin.prod_univ_succ, minor, tailRow, Matrix.submatrix_apply]

private theorem det_col (M : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    M.det = ∑ i, colSign i * M i 0 * (minor M i).det := by
  classical
  rw [Matrix.det_apply, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.det_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : i = 0 <;> simp [Fin.prod_univ_succ, minor, tailRow, Matrix.submatrix_apply,
    Equiv.Perm.decomposeFin.symm_sign, h, colSign, mul_smul_comm]

private noncomputable def colPoly (x f : Fin (n+1) → K) (q : ℕ) : K[X] :=
  ∑ i, C (f i) * (Lagrange.nodal (univ.erase i) x)^q

private theorem colPoly_degree (x f : Fin (n+1) → K) (q : ℕ) :
    (colPoly x f q).natDegree ≤ q*n := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc
    _ ≤ (C (f i)).natDegree + ((Lagrange.nodal (univ.erase i) x)^q).natDegree :=
      natDegree_mul_le
    _ ≤ q*n := by
      simp only [natDegree_C, zero_add]
      apply (natDegree_pow_le).trans
      simp [Lagrange.natDegree_nodal]

private theorem colPoly_at_row (x f : Fin (n+1) → K) (q : ℕ) (hq : 0 < q) (i : Fin (n+1)) :
    (colPoly x f q).eval (x i) =
      f i * ((Lagrange.nodal (univ.erase i) x).eval (x i))^q := by
  classical
  simp only [colPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow]
  apply Finset.sum_eq_single i
  · intro j _ hj
    rw [Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩),
      zero_pow (by omega : q ≠ 0), mul_zero]
  · simp

private theorem colPoly_at_regular (x f : Fin (n+1) → K) (q : ℕ) (t : K)
    (ht : ∀ i, t ≠ x i) :
    (colPoly x f q).eval t =
      ((Lagrange.nodal univ x).eval t)^q * ∑ i, f i * ((t-x i)⁻¹)^q := by
  classical
  simp only [colPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow,
    Lagrange.eval_nodal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : t - x i ≠ 0 := sub_ne_zero.mpr (ht i)
  have hprod := Finset.mul_prod_erase univ (fun j => t - x j) (mem_univ i)
  rw [← hprod, mul_pow]
  calc
    _ = f i * (∏ j ∈ univ.erase i, (t-x j))^q * ((t-x i)⁻¹ * (t-x i))^q := by simp [hd]
    _ = _ := by rw [mul_pow]; ring

private def nextMatrix (x : Fin (n+1) → K) (y : Fin n → K) (t : K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K := cauchy x (Fin.cons t y)

private def nextMinor (x : Fin (n+1) → K) (y : Fin n → K) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K := cauchy (x ∘ tailRow i) y

private theorem minor_next (x : Fin (n+1) → K) (y : Fin n → K) (t : K) (i : Fin (n+1)) :
    minor (nextMatrix x y t) i = nextMinor x y i := by
  ext a b
  simp [minor, nextMatrix, nextMinor, cauchy]

private theorem minor_next_sq (x : Fin (n+1) → K) (y : Fin n → K) (t : K) (i : Fin (n+1)) :
    minor ((nextMatrix x y t).map (fun a => a^2)) i =
      (nextMinor x y i).map (fun a => a^2) := by
  ext a b
  simp [minor, nextMatrix, nextMinor, cauchy]

private noncomputable def disPoly (x : Fin (n+1) → K) (y : Fin n → K) : K[X] :=
  colPoly x (fun i => colSign i * ((nextMinor x y i).map (fun a => a^2)).det) 2 -
  colPoly x (fun i => colSign i * (nextMinor x y i).det) 1 *
    colPoly x (fun i => (nextMinor x y i).permanent) 1

private theorem dis_at_regular (x : Fin (n+1) → K) (y : Fin n → K) (t : K)
    (ht : ∀ i, t ≠ x i) :
    (disPoly x y).eval t =
      ((Lagrange.nodal univ x).eval t)^2 *
        (((nextMatrix x y t).map (fun a => a^2)).det -
         (nextMatrix x y t).det * (nextMatrix x y t).permanent) := by
  classical
  rw [disPoly, eval_sub, eval_mul, colPoly_at_regular _ _ _ _ ht,
    colPoly_at_regular _ _ _ _ ht, colPoly_at_regular _ _ _ _ ht]
  rw [det_col ((nextMatrix x y t).map (fun a => a^2)), det_col (nextMatrix x y t),
    per_col (nextMatrix x y t)]
  simp only [Matrix.map_apply, minor_next, minor_next_sq, pow_one]
  have hzero (i : Fin (n+1)) : nextMatrix x y t i 0 = (t-x i)⁻¹ := by
    simp [nextMatrix, cauchy]
  simp only [hzero]
  simp_rw [mul_right_comm (colSign _ : K) _ ((t - x _)⁻¹ ^ 2),
           mul_right_comm (colSign _ : K) _ (t - x _)⁻¹,
           mul_comm ((nextMinor x y _).permanent) _]
  ring

private theorem dis_degree (x : Fin (n+1) → K) (y : Fin n → K) :
    (disPoly x y).natDegree ≤ 2*n := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (colPoly_degree _ _ _) (natDegree_mul_le.trans ?_)
  have h := add_le_add (colPoly_degree x (fun i => colSign i * (nextMinor x y i).det) 1)
    (colPoly_degree x (fun i => (nextMinor x y i).permanent) 1)
  simpa [two_mul] using h

private theorem dis_at_old (x : Fin (n+1) → K) (y : Fin n → K) (j : Fin n)
    (ht : ∀ i, y j ≠ x i) : (disPoly x y).eval (y j) = 0 := by
  rw [dis_at_regular x y _ ht]
  have hcol (k : Fin (n+1)) : nextMatrix x y (y j) k 0 = nextMatrix x y (y j) k j.succ := by
    simp [nextMatrix, cauchy]
  have hz := Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm hcol
  have hz' := Matrix.det_zero_of_column_eq
    (M := (nextMatrix x y (y j)).map (fun a => a^2)) (Fin.succ_ne_zero j).symm
    (fun k => congrArg (fun a => a^2) (hcol k))
  simp [hz, hz']

/-- Borchardt's identity for arbitrary Cauchy blocks. Squaring each entry
turns the product of the determinant and the permanent into one determinant.
The induction interpolates a cleared column at the row and remaining column nodes. -/
theorem borchardt_fin (m : ℕ) (x y : Fin m → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (cauchy x y).det * (cauchy x y).permanent = ((cauchy x y).map (fun a => a^2)).det := by
  classical
  induction m with
  | zero => simp [Matrix.det_isEmpty, Matrix.permanent_isEmpty]
  | succ n ih =>
    let y' : Fin n → K := y ∘ Fin.succ
    have hminor (i : Fin (n+1)) :
        (nextMinor x y' i).det * (nextMinor x y' i).permanent =
          ((nextMinor x y' i).map (fun a => a^2)).det := by
      apply ih (x ∘ tailRow i) y' (hx.comp ((Equiv.swap 0 i).injective.comp (Fin.succ_injective n)))
        (hy.comp (Fin.succ_injective n))
      exact fun a b => hxy _ _
    let nodes : Fin (n+1) ⊕ Fin n → K := Sum.elim x y'
    have hnodes : Function.Injective nodes := hx.sumElim (hy.comp (Fin.succ_injective n))
      (fun a b => hxy a b.succ)
    have hzero : disPoly x y' = 0 := by
      apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) hnodes.injOn
      · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        apply WithBot.coe_lt_coe.mpr
        calc
          _ ≤ 2*n := dis_degree x y'
          _ < _ := by simp only [card_univ, Fintype.card_sum, Fintype.card_fin]; norm_cast; omega
      · intro a _
        cases a with
        | inl i =>
          change (disPoly x y').eval (x i) = 0
          rw [disPoly, eval_sub, eval_mul, colPoly_at_row _ _ 2 (by decide),
            colPoly_at_row _ _ 1 (by decide), colPoly_at_row _ _ 1 (by decide), ← hminor i]
          ring
        | inr j =>
          exact dis_at_old x y' j (fun i => (hxy i j.succ).symm)
    have heval := congrArg (Polynomial.eval (y 0)) hzero
    rw [dis_at_regular x y' (y 0) (fun i => (hxy i 0).symm), eval_zero] at heval
    have hnonzero : ((Lagrange.nodal univ x).eval (y 0))^2 ≠ 0 :=
      pow_ne_zero _ (Lagrange.eval_nodal_not_at_node (fun i _ => (hxy i 0).symm))
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp heval).resolve_left hnonzero)
    have hnext : nextMatrix x y' (y 0) = cauchy x y := by
      have hc : Fin.cons (y 0) y' = y := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      rw [nextMatrix, hc]
    simpa only [hnext] using heq.symm

private theorem permanent_transport {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ K) :
    (M.submatrix e e).permanent = M.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

/-- The Borchardt identity holds with any finite index type, including the
subtype of a principal minor. -/
theorem borchardt {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → K)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (cauchy x y).det * (cauchy x y).permanent = ((cauchy x y).map (fun a => a^2)).det := by
  classical
  let e := (Fintype.equivFin ι).symm
  have h := borchardt_fin (Fintype.card ι) (x ∘ e) (y ∘ e) (hx.comp e.injective)
    (hy.comp e.injective) (fun i j => hxy _ _)
  change ((cauchy x y).submatrix e e).det * ((cauchy x y).submatrix e e).permanent =
    (((cauchy x y).map (fun a => a^2)).submatrix e e).det at h
  simpa only [Matrix.det_submatrix_equiv_self, permanent_transport] using h

end Borchardt
open Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scaled_borchardt (M : Matrix ι ι ℂ) (t : ℂ)
    (h : M.det * M.permanent = (M.map (fun a => a^2)).det) :
    (t • M).det * (t • M).permanent = ((t • M).map (fun a => a^2)).det := by
  have hh : (t • M).map (fun a => a^2) = t^2 • M.map (fun a => a^2) := by
    ext i j
    simp [mul_pow]
  rw [hh, Matrix.det_smul, Matrix.det_smul, Matrix.permanent_smul, ← h]
  simp [mul_pow, mul_assoc, mul_left_comm, pow_two]

private theorem ev_affine_ne (a b u v : ℂ) (h : a = b → u ≠ v) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, a + t*u ≠ b + t*v := by
  by_cases hab : a = b
  · subst b
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ)] with t ht
    simpa [ht, h rfl] using fun (hh : a + t*u = a + t*v) =>
      (h rfl) (mul_left_cancel₀ (show t ≠ 0 from ht) (add_left_cancel hh))
  · have hz : (a + (0:ℂ)*u) ≠ b + (0:ℂ)*v := by simpa
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact ContinuousAt.ne_iff_eventually_ne (f := fun t : ℂ => a + t*u)
      (g := fun t : ℂ => b+t*v) (by fun_prop) (by fun_prop) |>.mp hz

/-- A reciprocal Cauchy edge survives precisely when the endpoint and
starting color agree. Colors may be embedded in ℂ in any injective way. -/
noncomputable def colorCauchy (x y a b : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => if a i = b j then (y j - x i)⁻¹ else 0

private def moved (a x : ι → ℂ) (t : ℂ) (i : ι) := a i + t * x i

private theorem ev_inj_moved (x a : ι → ℂ) (hx : Function.Injective x) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, Function.Injective (moved a x t) := by
  have he : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i j : ι, i ≠ j →
      moved a x t i ≠ moved a x t j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ hh => (hh h).elim)
    · exact (ev_affine_ne (a i) (a j) (x i) (x j) (fun _ => hx.ne h)).mono (fun _ hh _ => hh)
  exact he.mono fun _ hh i j hij => by_contra (fun h => hh i j h hij)

private theorem per_cont : Continuous (Matrix.permanent : Matrix ι ι ℂ → ℂ) := by
  unfold Matrix.permanent
  fun_prop

/-- Endpoint color splitting extends Borchardt to color-masked Cauchy
matrices. This includes unbalanced color classes and disconnected cycles.
Only coincident endpoint colors require disjoint row and column nodes. -/
theorem borchardt_color (x y a b : ι → ℂ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, a i = b j → x i ≠ y j) :
    (colorCauchy x y a b).det * (colorCauchy x y a b).permanent =
      ((colorCauchy x y a b).map (fun z => z^2)).det := by
  classical
  let M (t : ℂ) := t • cauchy (moved a x t) (moved b y t)
  have hReg : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i j, moved a x t i ≠ moved b y t j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact ev_affine_ne _ _ _ _ (hxy i j)
  have heq : ∀ᶠ t : ℂ in 𝓝[≠] 0, (M t).det * (M t).permanent =
      ((M t).map (fun z => z^2)).det := by
    filter_upwards [ev_inj_moved x a hx, ev_inj_moved y b hy, hReg] with t hinx hiny hcross
    exact scaled_borchardt _ _ (borchardt _ _ hinx hiny hcross)
  have hconv : Tendsto M (𝓝[≠] 0) (𝓝 (colorCauchy x y a b)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hab : a i = b j
    · apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ)] with t ht
      have hdiff : y j - x i ≠ 0 := sub_ne_zero.mpr (hxy i j hab).symm
      simp only [colorCauchy, M, Matrix.smul_apply, smul_eq_mul, cauchy, moved, hab]
      change (y j - x i)⁻¹ = t * (b j + t * y j - (b j + t * x i))⁻¹
      rw [show b j + t*y j - (b j + t*x i) = t*(y j - x i) by ring, mul_inv_rev]
      field_simp [show t ≠ 0 from ht, hdiff]
    · have hden : (b j + (0:ℂ)*y j) - (a i + (0:ℂ)*x i) ≠ 0 := by
        simpa using sub_ne_zero.mpr (Ne.symm hab)
      have hcon : ContinuousAt (fun t : ℂ => t * ((b j + t*y j) - (a i + t*x i))⁻¹) 0 := by
        fun_prop (disch := exact hden)
      simpa [colorCauchy, hab, M, cauchy, moved] using hcon.continuousWithinAt
        (s := {(0 : ℂ)}ᶜ) |>.tendsto
  have leftC : Continuous (fun A : Matrix ι ι ℂ => A.det * A.permanent) :=
    continuous_id.matrix_det.mul per_cont
  have rightC : Continuous (fun A : Matrix ι ι ℂ => (A.map (fun z => z^2)).det) := by
    exact (continuous_id.matrix_map (continuous_id.pow 2)).matrix_det
  exact tendsto_nhds_unique_of_eventuallyEq (leftC.continuousAt.tendsto.comp hconv)
    (rightC.continuousAt.tendsto.comp hconv) heq

omit [Fintype ι] in
/-- Every principal minor in the color-trace determinant sum satisfies the
Borchardt identity by restriction of the node and endpoint maps. -/
theorem borchardt_color_minor (x y a b : ι → ℂ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, a i = b j → x i ≠ y j) (s : Finset ι) :
    let A := (colorCauchy x y a b).submatrix (Subtype.val : s → ι) Subtype.val
    A.det * A.permanent = (A.map (fun z => z^2)).det := by
  exact borchardt_color (x ∘ Subtype.val) (y ∘ Subtype.val) (a ∘ Subtype.val) (b ∘ Subtype.val)
    (hx.comp Subtype.val_injective) (hy.comp Subtype.val_injective) (fun i j => hxy _ _)

/-- For one Cauchy block every hypothesis of the two-determinant sum,
including Jacobi, Cauchy inversion, and all minor identities, is discharged. -/
theorem two_determinants_cauchy {K : Type*} [Field K] (x y d : ι → K)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    let A := cauchy x y
    let u i := -(Lagrange.nodal Finset.univ y).eval (x i) * Lagrange.nodalWeight Finset.univ x i
    let v j := (Lagrange.nodal Finset.univ x).eval (y j) * Lagrange.nodalWeight Finset.univ y j
    (∑ s : Finset ι, (∏ i ∈ sᶜ, d i) *
      (A.submatrix (Subtype.val : (sᶜ : Finset ι) → ι) Subtype.val).det *
      (A.submatrix (Subtype.val : s → ι) Subtype.val).permanent) =
      A.det * (Matrix.diagonal (fun i => u i * v i) * A.map (fun z => z^2) +
        Matrix.diagonal d).det := by
  obtain ⟨hUnit,hInv⟩ := cauchy_unit_and_inverse x y hx hy hxy
  apply two_determinant_assembly _ _ _ _ hUnit hInv
  intro s
  exact borchardt (x ∘ (Subtype.val : s → ι)) (y ∘ Subtype.val)
    (hx.comp Subtype.val_injective) (hy.comp Subtype.val_injective) (fun i j => hxy _ _)

section ColorBlocks
open Matrix
variable {K ι γ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype γ] [DecidableEq γ] {κ : γ → Type*} [∀ c, Fintype (κ c)] [∀ c, DecidableEq (κ c)]

/-- Independent row and column listings of equal-sized color classes
assemble their Cauchy inverse factors on the original labels. -/
theorem block_inverse (r s : ι ≃ Σ c, κ c) (B : ∀ c, Matrix (κ c) (κ c) K)
    (u v : ∀ c, κ c → K) (hU : ∀ c, IsUnit (B c).det)
    (hI : ∀ c, (B c)⁻¹.transpose = diagonal (u c) * B c * diagonal (v c)) :
    let A := (blockDiagonal' B).submatrix r s
    IsUnit A.det ∧ A⁻¹.transpose =
      diagonal (fun i => u (r i).1 (r i).2) * A * diagonal (fun i => v (s i).1 (s i).2) := by
  classical
  let A := (blockDiagonal' B).submatrix r s
  let D := (blockDiagonal' (fun c => (B c)⁻¹)).submatrix s r
  have hAD : A * D = 1 := by
    rw [show A * D = ((blockDiagonal' B) * blockDiagonal' (fun c => (B c)⁻¹)).submatrix r r by
      exact Matrix.submatrix_mul_equiv ..]
    rw [← blockDiagonal'_mul]
    have hprod : (fun c => B c * (B c)⁻¹) = (1 : ∀ c, Matrix (κ c) (κ c) K) := by
      funext c
      exact Matrix.mul_nonsing_inv _ (hU c)
    rw [hprod, blockDiagonal'_one, submatrix_one_equiv]
  refine ⟨?_, ?_⟩
  · have hdet := congrArg Matrix.det hAD
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_of_mul_isUnit_left (hdet ▸ isUnit_one)
  change A⁻¹.transpose = _
  rw [Matrix.inv_eq_right_inv hAD]
  ext i j
  simp only [D, transpose_apply, submatrix_apply, mul_diagonal, diagonal_mul]
  rcases hr : r i with ⟨c,ri⟩
  rcases hs : s j with ⟨d,sj⟩
  by_cases he : c = d
  · subst d
    have hh := congrArg (fun T : Matrix (κ c) (κ c) K => T ri sj) (hI c)
    simpa [blockDiagonal'_apply_eq, diagonal_mul, mul_diagonal] using hh
  · simp [blockDiagonal'_apply_ne, he, Ne.symm he]

/-- Two determinants for the signed principal-minor sum with an arbitrary
balanced endpoint coloring. The two equivalences enumerate the rows and
columns of each color class independently, allowing unequal class sizes. -/
theorem two_determinants_balanced (r s : ι ≃ Σ c, κ c) (tag : γ ↪ ℂ)
    (x y : (Σ c, κ c) → ℂ) (d : ι → ℂ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ c i j, x ⟨c,i⟩ ≠ y ⟨c,j⟩) :
    let xc c (i : κ c) := x ⟨c,i⟩
    let yc c (j : κ c) := y ⟨c,j⟩
    let u c i := -(Lagrange.nodal Finset.univ (yc c)).eval (xc c i) *
      Lagrange.nodalWeight Finset.univ (xc c) i
    let v c j := (Lagrange.nodal Finset.univ (xc c)).eval (yc c j) *
      Lagrange.nodalWeight Finset.univ (yc c) j
    let A := colorCauchy (x ∘ r) (y ∘ s) (fun i => tag (r i).1) (fun j => tag (s j).1)
    (∑ L : Finset ι, (∏ i ∈ Lᶜ, d i) *
      (A.submatrix (Subtype.val : (Lᶜ : Finset ι) → ι) Subtype.val).det *
      (A.submatrix (Subtype.val : L → ι) Subtype.val).permanent) =
      A.det * (Matrix.diagonal (fun i => u (r i).1 (r i).2 * v (s i).1 (s i).2) *
        A.map (fun z => z^2) + Matrix.diagonal d).det := by
  classical
  dsimp only
  let xc c (i : κ c) := x ⟨c,i⟩
  let yc c (j : κ c) := y ⟨c,j⟩
  let B c := cauchy (xc c) (yc c)
  let A := colorCauchy (x ∘ r) (y ∘ s) (fun i => tag (r i).1) (fun j => tag (s j).1)
  have hic (c : γ) := cauchy_unit_and_inverse (xc c) (yc c)
    (hx.comp (fun i j h => by simpa using h)) (hy.comp (fun i j h => by simpa using h)) (hxy c)
  have hA : A = (blockDiagonal' B).submatrix r s := by
    ext i j
    simp only [A, colorCauchy, Function.comp_apply, Matrix.submatrix_apply]
    rcases hr : r i with ⟨c,ri⟩
    rcases hs : s j with ⟨d,sj⟩
    by_cases hh : c = d
    · subst d
      simp [B, xc, yc, cauchy, blockDiagonal'_apply_eq]
    · simp [blockDiagonal'_apply_ne, hh]
  have hu := block_inverse r s B _ _ (fun c => (hic c).1) (fun c => (hic c).2)
  change IsUnit ((blockDiagonal' B).submatrix r s).det ∧ _ at hu
  rw [← hA] at hu
  apply two_determinant_assembly A _ _ d hu.1 hu.2
  intro L
  apply borchardt_color_minor _ _ _ _ (hx.comp r.injective) (hy.comp s.injective) _ L
  intro i j hij
  have htags : (r i).1 = (s j).1 := tag.injective hij
  change x (r i) ≠ y (s j)
  rcases hr : r i with ⟨c,ri⟩
  rcases hs : s j with ⟨d,sj⟩
  rw [hr, hs] at htags
  change c = d at htags
  subst d
  exact hxy _ _ _

end ColorBlocks

end Amplitude.MHV
