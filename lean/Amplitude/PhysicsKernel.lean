import Mathlib

namespace Amplitude.Kinematics
open Matrix

abbrev Spinor := Fin 2 → ℂ
abbrev Color (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def bracket (x y : Spinor) : ℂ := x 0 * y 1 - x 1 * y 0

/-- The four momentum-conservation equations in raw on-shell coordinates. -/
def X (n : ℕ) : Set ((Fin n → Spinor) × (Fin n → Spinor)) :=
  {p | ∀ a b : Fin 2, ∑ i, p.1 i a * p.2 i b = 0}

def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

noncomputable def parkeTaylor {n : ℕ} (hn : 0 < n) (l : Fin n → Spinor)
    (r s : Fin n) (order : Equiv.Perm (Fin n)) : ℂ :=
  bracket (l r) (l s) ^ 4 /
    ∏ i, bracket (l (order i)) (l (order (next hn i)))

/-- The cyclic trace sum. Summing all permutations counts each rotation n times. -/
noncomputable def traceSum {n N : ℕ} (hn : 0 < n) (l : Fin n → Spinor)
    (r s : Fin n) (colors : Fin n → Color N) : ℂ :=
  (∑ o : Equiv.Perm (Fin n), (List.ofFn (colors ∘ o)).prod.trace *
      parkeTaylor hn l r s o) / n

noncomputable def hodgesMatrix {n : ℕ} (l t : Fin n → Spinor) (x y : Spinor) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if i = j then
    -∑ a ∈ Finset.univ.erase i, bracket (t i) (t a) * bracket (l a) x *
      bracket (l a) y / (bracket (l i) (l a) * bracket (l i) x * bracket (l i) y)
  else bracket (t i) (t j) / bracket (l i) (l j)

def triple {n : ℕ} (l : Fin n → Spinor) (a : Fin 3 → Fin n) : ℂ :=
  bracket (l (a 0)) (l (a 1)) * bracket (l (a 1)) (l (a 2)) *
    bracket (l (a 2)) (l (a 0))

/-- Delete the three complementary rows and columns indexed by a,b. The caller
supplies the surviving row/column order and its cofactor sign. -/
noncomputable def reducedHodges {m : ℕ} (l t : Fin (m+3) → Spinor) (x y : Spinor)
    (rows cols : Fin m ↪ Fin (m+3)) (a b : Fin 3 ↪ Fin (m+3))
    (_hr : Disjoint (Set.range rows) (Set.range a))
    (_hc : Disjoint (Set.range cols) (Set.range b)) (sign : ℤˣ) : ℂ :=
  ((sign : ℤ) : ℂ) * ((hodgesMatrix l t x y).submatrix rows cols).det /
    (triple l a * triple l b)

/-- Interface on a coalesced family of simple, incompatible matching cuts.
The inverse propagator slopes use the same transverse coordinate as the residue. -/
structure MatchingFactorization (cuts : Type) [Fintype cuts] where
  tree : LaurentSeries ℂ
  leftMHV : cuts → ℂ
  rightMHV : cuts → ℂ
  inverseSlopes : cuts → ℂ
  simple : ∀ i : ℤ, i < -1 → tree.coeff i = 0
  residue : tree.coeff (-1) = ∑ c, inverseSlopes c * leftMHV c * rightMHV c

/-- Interface after one helicity-selecting pair for every parent. Each copy has
the same parent helicity. The square is bilinear on complexified kinematics. -/
structure ChiralFactorization (colors : Type) [Fintype colors] where
  leadingCoefficient : ℂ
  pairNormalization : ℂ
  normalization_ne_zero : pairNormalization ≠ 0
  parentAmplitude : colors → ℂ
  doublePole : leadingCoefficient = pairNormalization * ∑ c, parentAmplitude c ^ 2

end Amplitude.Kinematics
