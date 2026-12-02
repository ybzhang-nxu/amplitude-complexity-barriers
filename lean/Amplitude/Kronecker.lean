import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Ring

namespace Amplitude.Kronecker

/-- Exponents of a monomial in the successive parameters δ, e, t. -/
structure Exponents where
  delta : ℕ
  e : ℕ
  t : ℕ
  deriving DecidableEq

def degree (b : ℕ) (a : Exponents) : ℕ := b * (b * a.delta + a.e) + a.t

def earlier (x y : Exponents) : Prop :=
  x.delta < y.delta ∨ x.delta = y.delta ∧
    (x.e < y.e ∨ x.e = y.e ∧ x.t < y.t)

def fits (b : ℕ) (x : Exponents) : Prop := x.e < b ∧ x.t < b

private theorem pair_lt {b i j r s : ℕ} (hr : r < b) (h : i < j) :
    b*i+r < b*j+s := by
  calc
    b*i+r < b*i+b := Nat.add_lt_add_left hr _
    _ = b*(i+1) := by ring
    _ ≤ b*j := Nat.mul_le_mul_left b h
    _ ≤ b*j+s := Nat.le_add_right _ _

/-- Lexicographic order is preserved on the whole finite support. -/
theorem degree_lt {b : ℕ} {x y : Exponents} (hx : fits b x) (h : earlier x y) :
    degree b x < degree b y := by
  rcases h with h | ⟨hd, he | ⟨he, ht⟩⟩
  · exact pair_lt hx.2 (pair_lt hx.1 h)
  · apply pair_lt hx.2
    simpa [hd] using Nat.add_lt_add_left he (b*y.delta)
  · unfold degree
    simp only [hd, he]
    exact Nat.add_lt_add_left ht _

theorem trichotomy (x y : Exponents) : earlier x y ∨ x = y ∨ earlier y x := by
  rcases x with ⟨d,e,t⟩
  rcases y with ⟨d',e',t'⟩
  simp [earlier, Exponents.mk.injEq]
  omega

theorem degree_inj {b : ℕ} {x y : Exponents} (hx : fits b x) (hy : fits b y)
    (h : degree b x = degree b y) : x = y := by
  rcases trichotomy x y with hlt | heq | hgt
  · exact False.elim ((degree_lt hx hlt).ne h)
  · exact heq
  · exact False.elim ((degree_lt hy hgt).ne h.symm)

/-- One base works for every numerator and denominator by taking their union of supports. -/
theorem exists_base (s : Finset Exponents) : ∃ b : ℕ, 1 < b ∧ ∀ x ∈ s, fits b x := by
  refine ⟨s.sup (fun x => max x.e x.t) + 2, by omega, ?_⟩
  intro x hx
  have hm := Finset.le_sup (f := fun x : Exponents => max x.e x.t) hx
  have he := le_max_left x.e x.t
  have ht := le_max_right x.e x.t
  constructor <;> omega

/-- The coefficient at the encoded univariate degree equals the original coefficient. -/
theorem coefficient_at {R : Type*} [AddCommMonoid R] {b : ℕ}
    (s : Finset Exponents) (c : Exponents → R) (hs : ∀ x ∈ s, fits b x)
    {a : Exponents} (ha : a ∈ s) :
    (∑ x ∈ s, if degree b x = degree b a then c x else 0) = c a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro x hx hxa
    exact if_neg (fun heq => hxa (degree_inj (hs x hx) (hs a ha) heq))
  · intro h
    exact (h ha).elim

/-- There are no lower degree terms when a is the first monomial on the support. -/
theorem below_first {R : Type*} [AddCommMonoid R] {b : ℕ}
    (s : Finset Exponents) (c : Exponents → R) {a : Exponents} (ha : fits b a)
    (first : ∀ x ∈ s, x = a ∨ earlier a x) {m : ℕ} (hm : m < degree b a) :
    (∑ x ∈ s, if degree b x = m then c x else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  apply if_neg
  rcases first x hx with rfl | hlt
  · exact hm.ne'
  · exact (hm.trans (degree_lt ha hlt)).ne'

/-- The polynomial after δ ↦ t^(b²), e ↦ t^b in a finite monomial expansion. -/
noncomputable def specialize {R : Type*} [Semiring R]
    (b : ℕ) (s : Finset Exponents) (c : Exponents → R) : Polynomial R :=
  ∑ x ∈ s, Polynomial.monomial (degree b x) (c x)

theorem initial_term {R : Type*} [Semiring R] {b : ℕ}
    (s : Finset Exponents) (c : Exponents → R) (hs : ∀ x ∈ s, fits b x)
    {a : Exponents} (ha : a ∈ s) (hc : c a ≠ 0)
    (first : ∀ x ∈ s, x = a ∨ earlier a x) :
    (specialize b s c).natTrailingDegree = degree b a ∧
    (specialize b s c).coeff (degree b a) = c a := by
  have at_a : (specialize b s c).coeff (degree b a) = c a := by
    simpa only [specialize, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      using coefficient_at s c hs ha
  refine ⟨le_antisymm ?_ ?_, at_a⟩
  · apply Polynomial.natTrailingDegree_le_of_mem_supp
    exact Polynomial.mem_support_iff.mpr (at_a.trans_ne hc)
  · have hne : specialize b s c ≠ 0 := by
      intro h
      simp [h] at at_a
      exact hc at_a.symm
    apply Polynomial.le_natTrailingDegree hne
    intro m hm
    simpa only [specialize, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      using below_first s c (hs a ha) first hm

end Amplitude.Kronecker
