import Amplitude.Kronecker
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Lex

namespace Amplitude.ParameterLimits

/-- Encode exponents in the order in which the successive limits are taken.
The first coordinate receives the largest power of the base. -/
def index (b : ℕ) (x : List ℕ) : ℕ := Nat.ofDigits b x.reverse

private theorem index_cons (b i : ℕ) (x : List ℕ) :
    index b (i :: x) = index b x + b^x.length * i := by
  simp [index, Nat.ofDigits_append, Nat.ofDigits_singleton]

/-- A common base for every numerator and denominator of a finite gate tape. -/
theorem common_base (s : Finset (List ℕ)) :
    ∃ b, 1 < b ∧ ∀ x ∈ s, ∀ i ∈ x, i < b := by
  refine ⟨s.sup (fun x => x.toFinset.sup id) + 2, by omega, ?_⟩
  intro x hx i hi
  have h₁ := Finset.le_sup (f := id) (List.mem_toFinset.mpr hi)
  have h₂ := Finset.le_sup (f := fun x : List ℕ => x.toFinset.sup id) hx
  change i ≤ x.toFinset.sup id at h₁
  omega

theorem lex_index {b : ℕ} (hb : 1 < b) {x y : List ℕ}
    (lex : x.Lex (· < ·) y) (hlen : x.length = y.length)
    (hx : ∀ i ∈ x, i < b) : index b x < index b y := by
  induction lex with
  | nil => simp at hlen
  | @rel a u c v h =>
    have hs : u.length = v.length := by simpa using hlen
    have small : index b u < b^u.length := by
      simpa [index] using (Nat.ofDigits_lt_base_pow_length (l := u.reverse) hb
        (fun q hq => hx q (List.mem_cons_of_mem _ (List.mem_reverse.mp hq))))
    rw [index_cons, index_cons, ← hs]
    calc
      index b u + b^u.length * a < b^u.length + b^u.length * a :=
        Nat.add_lt_add_right small _
      _ = b^u.length * (a+1) := by ring
      _ ≤ b^u.length * c := Nat.mul_le_mul_left _ h
      _ ≤ index b v + b^u.length * c := Nat.le_add_left _ _
  | @cons a u v _ ih =>
    have hs : u.length = v.length := by simpa using hlen
    rw [index_cons, index_cons, ← hs]
    exact Nat.add_lt_add_right (ih hs (fun q hq => hx q (List.mem_cons_of_mem _ hq))) _

/-- The initial exponent and coefficient of a polynomial after collapsing
any finite list of limit parameters to powers of one uniformizer. -/
theorem leading_term {R : Type*} [Semiring R] {b : ℕ} (hb : 1 < b)
    (s : Finset (List ℕ)) (c : List ℕ → R) {a : List ℕ} (ha : a ∈ s) (hc : c a ≠ 0)
    (digits : ∀ i ∈ a, i < b) (arity : ∀ x ∈ s, a.length = x.length)
    (first : ∀ x ∈ s, a = x ∨ a.Lex (· < ·) x) :
    let f := ∑ x ∈ s, Polynomial.monomial (index b x) (c x)
    f.natTrailingDegree = index b a ∧ f.coeff (index b a) = c a := by
  classical
  dsimp only
  let f := ∑ x ∈ s, Polynomial.monomial (index b x) (c x)
  have order : ∀ x ∈ s, x ≠ a → index b a < index b x := by
    intro x hx hxa
    exact lex_index hb ((first x hx).resolve_left (Ne.symm hxa)) (arity x hx) digits
  have at_a : f.coeff (index b a) = c a := by
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · exact fun x hx hxa => if_neg (order x hx hxa).ne'
    · exact fun h => (h ha).elim
  refine ⟨le_antisymm (Polynomial.natTrailingDegree_le_of_mem_supp _
    (Polynomial.mem_support_iff.mpr (at_a.trans_ne hc))) ?_, at_a⟩
  have hf : f ≠ 0 := by
    intro h
    exact hc (by simpa [h] using at_a.symm)
  apply Polynomial.le_natTrailingDegree hf
  intro m hm
  simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro x hx
  apply if_neg
  by_cases h : x = a
  · simpa [h] using hm.ne'
  · exact (hm.trans (order x hx h)).ne'

end Amplitude.ParameterLimits
