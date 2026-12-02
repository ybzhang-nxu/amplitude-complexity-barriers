import Amplitude.FullWeightPermanent

namespace Amplitude.FullWeight.TreeWitness

abbrev Color := Matrix (Fin 2) (Fin 2) ℝ

inductive RootKind where
  | e | f | h

def color : RootKind → Color
  | .e => !![0,1; 0,0]
  | .f => !![0,0; 1,0]
  | .h => !![1,0; 0,-1]

def Allowed (x : Color) : Prop := ∃ (s : ℝ) (g : RootKind), x = s • color g
def bracket (x y : Color) := x*y-y*x

theorem h_e : bracket (color .h) (color .e) = (2:ℝ) • color .e := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [color, bracket, Matrix.mul_apply, Fin.sum_univ_two]
theorem h_f : bracket (color .h) (color .f) = (-2:ℝ) • color .f := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [color, bracket, Matrix.mul_apply, Fin.sum_univ_two]
theorem e_f : bracket (color .e) (color .f) = color .h := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [color, bracket, Matrix.mul_apply, Fin.sum_univ_two]

theorem h_ne_zero : color .h ≠ 0 := by
  intro eq
  have h := congrArg (fun A : Color => A 0 0) eq
  norm_num [color] at h

private theorem basic (g) : Allowed (color g) := ⟨1,g,(one_smul _ _).symm⟩
private theorem scaled_bracket_right (x y : Color) (s : ℝ) :
    bracket x (s • y) = s • bracket x y := by
  simp [bracket, smul_sub]
private theorem scaled_bracket_left (x y : Color) (s : ℝ) :
    bracket (s • x) y = s • bracket x y := by
  simp [bracket, smul_sub]

/-- Every multiple of a root or Cartan generator is a commutator of
two traceless colors of the same three permitted kinds. -/
theorem bracket_preimage {x : Color} (hx : Allowed x) :
    ∃ a b, Allowed a ∧ Allowed b ∧ bracket a b = x := by
  obtain ⟨s,g,rfl⟩ := hx
  cases g with
  | e =>
    refine ⟨color .h, (s/2) • color .e, basic _, ⟨s/2,_,rfl⟩, ?_⟩
    rw [scaled_bracket_right, h_e, smul_smul]
    congr 1; ring
  | f =>
    refine ⟨color .h, (-s/2) • color .f, basic _, ⟨-s/2,_,rfl⟩, ?_⟩
    rw [scaled_bracket_right, h_f, smul_smul]
    congr 1; ring
  | h =>
    exact ⟨s • color .e, color .f, ⟨s,_,rfl⟩, basic _, by rw [scaled_bracket_left, e_f]⟩

private def join {d} (l r : Leaf d → Color) : Leaf (d+1) → Color
  | (false,t) => l t
  | (true,t) => r t

private theorem join_eval {d} (l r : Leaf d → Color) :
    rowBracket (d+1) (join l r) = bracket (rowBracket d l) (rowBracket d r) := rfl

private theorem join_allowed {d} {l r : Leaf d → Color}
    (hl : ∀ t, Allowed (l t)) (hr : ∀ t, Allowed (r t)) : ∀ t, Allowed (join l r t) := by
  rintro ⟨b,i⟩
  cases b
  · exact hl i
  · exact hr i

private theorem unmarked (d : ℕ) {x : Color} (hx : Allowed x) :
    ∃ f : Leaf d → Color, (∀ t, Allowed (f t)) ∧ rowBracket d f = x := by
  induction d generalizing x with
  | zero => exact ⟨fun _ => x, fun _ => hx, rfl⟩
  | succ d ih =>
    obtain ⟨a,b,ha,hb,h⟩ := bracket_preimage hx
    obtain ⟨l,hl,he⟩ := ih ha
    obtain ⟨r,hr,hf⟩ := ih hb
    exact ⟨join l r, join_allowed hl hr, by rw [join_eval, he, hf, h]⟩

private def leftmost : (d : ℕ) → Leaf d
  | 0 => PUnit.unit
  | d+1 => (false,leftmost d)

/-- With one or more brackets above the marked H, the marked subtree can
produce E. The first sibling is E/2 and each subsequent sibling is -H/2. -/
private theorem marked_e (d : ℕ) :
    ∃ f : Leaf (d+1) → Color, (∀ t, Allowed (f t)) ∧ f (leftmost _) = color .h ∧
      rowBracket _ f = color .e := by
  induction d with
  | zero =>
    let l : Leaf 0 → Color := fun _ => color .h
    let r : Leaf 0 → Color := fun _ => (1/2:ℝ) • color .e
    refine ⟨join l r, join_allowed (fun _ => basic _) (fun _ => ⟨_,_,rfl⟩), rfl, ?_⟩
    change bracket (color .h) ((1/2:ℝ) • color .e) = _
    rw [scaled_bracket_right, h_e, smul_smul]
    norm_num
  | succ d ih =>
    obtain ⟨l,hl,hm,he⟩ := ih
    obtain ⟨r,hr,hf⟩ := unmarked (d+1) (x := (-1/2:ℝ) • color .h) ⟨_,_,rfl⟩
    refine ⟨join l r,join_allowed hl hr,hm,?_⟩
    rw [join_eval, he, hf, scaled_bracket_right]
    have h : bracket (color .e) (color .h) = -((2:ℝ) • color .e) := by
      rw [← h_e]
      exact bracket_swap _ _
    rw [h, smul_neg, smul_smul]
    norm_num

private theorem marked_h (d : ℕ) (m : Leaf (d+2)) :
    ∃ f : Leaf (d+2) → Color, (∀ t, Allowed (f t)) ∧ f m = color .h ∧
      (rowBracket _ f = color .h ∨ rowBracket _ f = -color .h) := by
  obtain ⟨l,hl,hm,he⟩ := marked_e d
  obtain ⟨r,hr,hf⟩ := unmarked (d+1) (basic .f)
  let f := join l r
  have root : rowBracket (d+2) f = color .h := by
    rw [show f = join l r from rfl, join_eval, he, hf, e_f]
  obtain ⟨s,sign⟩ := row_sign (R := Color) (d+2) m (leftmost (d+2))
  refine ⟨f ∘ move _ m (leftmost _), fun t => join_allowed hl hr _, ?_, ?_⟩
  · simp only [Function.comp_apply, move_marked]; exact hm
  · rw [sign f,root]
    cases s <;> simp

noncomputable local instance (d : ℕ) : DecidableEq (Leaf d) := Classical.decEq _

/-- Actual twin assignments for every marked position of every complete row
of size 2^(d+2). Both marked inputs equal H and give the same term for the two
orientations. The other sites use commutators; the last row root is ±H. -/
theorem marked_twin_witness (d : ℕ) (m : Leaf (d+2)) :
    ∃ u v : Leaf (d+2) → Color,
      (∀ t, Allowed (u t) ∧ Allowed (v t)) ∧ u m = color .h ∧ v m = color .h ∧
      (let root := rowBracket (d+2) (fun t => if t=m then v t else bracket (u t) (v t))
       root = color .h ∨ root = -color .h) := by
  classical
  obtain ⟨f,hf,hm,hroot⟩ := marked_h d m
  choose a b ha hb hab using fun t => bracket_preimage (hf t)
  let u := fun t => if t=m then color .h else a t
  let v := fun t => if t=m then color .h else b t
  have eff : (fun t => if t=m then v t else bracket (u t) (v t)) = f := by
    funext t
    by_cases h : t=m
    · simp [h, v, hm]
    · simp [h, u, v, hab]
  refine ⟨u,v,?_,by simp [u],by simp [v],?_⟩
  · intro t
    by_cases h : t=m
    · simp [u,v,h,basic]
    · simpa [u,v,h] using And.intro (ha t) (hb t)
  · simpa only [eff] using hroot

/-- A Hermitian-basis tensor whose components share a nonzero complex phase
and whose real part vector has a nonzero component has nonzero bilinear square. -/
theorem common_phase_square {ι : Type*} [Fintype ι] (phase : ℂ) (hp : phase ≠ 0) (a : ι → ℝ)
    (i : ι) (hi : a i ≠ 0) :
    (∑ k, (phase * (a k : ℂ))^2) ≠ 0 := by
  have hpos : 0 < ∑ k, (a k)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hne : (∑ k, (a k : ℂ)^2) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  simpa only [mul_pow, ← Finset.mul_sum] using mul_ne_zero (pow_ne_zero 2 hp) hne

end Amplitude.FullWeight.TreeWitness
