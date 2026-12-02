import Amplitude.DivisionElimination
import Statement
import Nc.Final.CClasses

namespace Amplitude.JetCompiler
open MvPolynomial

variable {F V : Type} [Field F]
local notation "P" => MvPolynomial V F

/-- Each entry of this finite shared tape is a variable, a scalar constant,
or the sum or product of two entries at strictly smaller addresses. -/
structure Tape (F V : Type) [Field F] where
  size : ℕ
  cell : ℕ → MvPolynomial V F
  legal : ∀ i < size, Nc.IsStep cell i

def seen (T : Tape F V) (p : P) : Prop := ∃ i < T.size, T.cell i = p

def Ext (T U : Tape F V) (n : ℕ) : Prop :=
  (∀ p, seen T p → seen U p) ∧ U.size ≤ T.size + n

private theorem refl (T : Tape F V) : Ext T T 0 := ⟨fun _ h => h, by simp⟩
private theorem trans {T U W : Tape F V} {n m : ℕ} (e : Ext T U n) (d : Ext U W m) :
    Ext T W (n+m) := ⟨fun _ h => d.1 _ (e.1 _ h), by have := e.2; have := d.2; omega⟩
private theorem mono {T U : Tape F V} {n m : ℕ} (e : Ext T U n) (h : n ≤ m) : Ext T U m :=
  ⟨e.1, by have := e.2; omega⟩

inductive Ready (T : Tape F V) : P → Prop where
 | var (v : V) : Ready T (X v)
 | scalar (a : F) : Ready T (C a)
 | add {a b : P} : seen T a → seen T b → Ready T (a+b)
 | mul {a b : P} : seen T a → seen T b → Ready T (a*b)

private theorem append (T : Tape F V) {p : P} (ok : Ready T p) :
    ∃ U, Ext T U 1 ∧ seen U p := by
  classical
  let f := Function.update T.cell T.size p
  have prev (i : ℕ) (hi : i < T.size) : f i = T.cell i := Function.update_of_ne hi.ne _ _
  have last : f T.size = p := Function.update_self ..
  have legal : ∀ i < T.size+1, Nc.IsStep f i := by
    intro i hi
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with h | rfl
    · have step := T.legal i h
      rcases step with ⟨j,e⟩ | ⟨a,e⟩ | ⟨j,hj,k,hk,e⟩ | ⟨j,hj,k,hk,e⟩
      · exact Or.inl ⟨j,(prev _ h).trans e⟩
      · exact Or.inr (Or.inl ⟨a,(prev _ h).trans e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk,by rw [prev _ h, prev _ (hj.trans h), prev _ (hk.trans h), e]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk,by rw [prev _ h, prev _ (hj.trans h), prev _ (hk.trans h), e]⟩))
    · cases ok with
      | var j => exact Or.inl ⟨j,last⟩
      | scalar a => exact Or.inr (Or.inl ⟨a,last⟩)
      | add ha hb =>
        obtain ⟨j,hj,ej⟩ := ha; obtain ⟨k,hk,ek⟩ := hb
        exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk,by rw [last,prev _ hj,prev _ hk,ej,ek]⟩))
      | mul ha hb =>
        obtain ⟨j,hj,ej⟩ := ha; obtain ⟨k,hk,ek⟩ := hb
        exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk,by rw [last,prev _ hj,prev _ hk,ej,ek]⟩))
  refine ⟨⟨T.size+1,f,legal⟩,⟨?_,le_rfl⟩,T.size,Nat.lt_succ_self _,last⟩
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,hj.trans (Nat.lt_succ_self _),prev _ hj⟩

/-- Sum of m products of already available polynomials, on the same tape. -/
private theorem dot (T : Tape F V) (m : ℕ) (a b : ℕ → P)
    (ha : ∀ i < m, seen T (a i)) (hb : ∀ i < m, seen T (b i)) :
    ∃ U, Ext T U (2*m+1) ∧ seen U (∑ i ∈ Finset.range m, a i * b i) := by
  induction m with
  | zero => simpa using append T (.scalar (0 : F))
  | succ m ih =>
    obtain ⟨U,e,hs⟩ := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    obtain ⟨W,f,hm⟩ := append U (.mul (e.1 _ (ha m (Nat.lt_succ_self _))) (e.1 _ (hb m (Nat.lt_succ_self _))))
    obtain ⟨Z,g,hz⟩ := append W (.add (f.1 _ hs) hm)
    refine ⟨Z, mono (trans (trans e f) g) (by omega), ?_⟩
    simpa [Finset.sum_range_succ] using hz

/-- Produce each output coefficient exactly once, retaining it for every
subsequent read. -/
private theorem assemble_prefix (T : Tape F V) (q : ℕ → P) (w : ℕ → ℕ) (m : ℕ)
    (next : ∀ n < m, ∀ U, (∀ p, seen T p → seen U p) →
      (∀ i < n, seen U (q i)) → ∃ W, Ext U W (w n) ∧ seen W (q n)) :
    ∃ U, Ext T U (∑ i ∈ Finset.range m, w i) ∧ ∀ i < m, seen U (q i) := by
  induction m with
  | zero => exact ⟨T, by simpa using refl T, by simp⟩
  | succ m ih =>
    obtain ⟨U,e,hs⟩ := ih (fun n hn => next n (Nat.lt_succ_of_lt hn))
    obtain ⟨W,f,hw⟩ := next m (Nat.lt_succ_self _) U e.1 hs
    refine ⟨W,by simpa [Finset.sum_range_succ] using trans e f,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact f.1 _ (hs i h)
    · exact hw


abbrev Series (F V : Type) [Field F] := PowerSeries (MvPolynomial V F)

private theorem quotient_coeff (f g q : Series F V) (a : F) (ha : a ≠ 0)
    (unit : PowerSeries.coeff 0 g = C a) (eq : q*g = f) (n : ℕ) :
    PowerSeries.coeff n q = C a⁻¹ * PowerSeries.coeff n f + C (-a⁻¹) *
      ∑ j ∈ Finset.range n, PowerSeries.coeff j q * PowerSeries.coeff (n-j) g := by
  have h := congrArg (PowerSeries.coeff (R := P) n) eq
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at h
  simp only [Nat.sub_self, unit] at h
  rw [← h, map_neg]
  have cancel : C a⁻¹ * C a = (1 : P) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  linear_combination -(PowerSeries.coeff n q) * cancel

/-- The variable leaf along the affine expansion line a+z(X-a). -/
noncomputable def lineInput (v : V) (a : F) : Series F V :=
  PowerSeries.C (C a) + PowerSeries.X * PowerSeries.C (X v - C a)

/-- A shared rational gate after shifting the variables to a common scalar
center. At a quotient the denominator is required to have a nonzero scalar
constant term; later coefficients may be multivariate polynomials. -/
inductive Rule (s : ℕ → Series F V) (i : ℕ) : Prop where
  | scalar (a : F) (e : s i = PowerSeries.C (C a)) : Rule s i
  | var (v : V) (a : F) (e : s i = lineInput v a) : Rule s i
  | add (j k : Fin i) (e : s i = s j + s k) : Rule s i
  | sub (j k : Fin i) (e : s i = s j - s k) : Rule s i
  | mul (j k : Fin i) (e : s i = s j * s k) : Rule s i
  | div (j k : Fin i) (a : F) (nz : a ≠ 0) (unit : PowerSeries.coeff 0 (s k) = C a)
      (e : s i * s k = s j) : Rule s i

private theorem coeff_step {s : ℕ → Series F V} {i d n : ℕ} (hn : n ≤ d)
    (r : Rule s i) (T : Tape F V)
    (prev : ∀ j < i, ∀ l ≤ d, seen T (PowerSeries.coeff l (s j)))
    (same : ∀ l < n, seen T (PowerSeries.coeff l (s i))) :
    ∃ U, Ext T U (2*n+7) ∧ seen U (PowerSeries.coeff n (s i)) := by
  cases r with
  | scalar a e =>
    obtain ⟨U,f,h⟩ := append T (.scalar (if n = 0 then a else 0))
    refine ⟨U,mono f (by omega), ?_⟩
    by_cases h0 : n = 0 <;> simp_all [PowerSeries.coeff_C]
  | var v a e =>
    cases n with
    | zero =>
      obtain ⟨U,f,h⟩ := append T (.scalar a)
      exact ⟨U,mono f (by omega), by simpa [e,lineInput] using h⟩
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨U,f,h⟩ := append T (.scalar (-a))
        obtain ⟨W,g,w⟩ := append U (.var v)
        obtain ⟨Z,b,z⟩ := append W (.add w (g.1 _ h))
        exact ⟨Z,mono (trans (trans f g) b) (by omega),by simpa [e,lineInput,sub_eq_add_neg] using z⟩
      | succ n =>
        obtain ⟨U,f,h⟩ := append T (.scalar (0 : F))
        exact ⟨U,mono f (by omega), by simpa [e,lineInput] using h⟩
  | add j k e =>
    obtain ⟨U,f,h⟩ := append T (.add (prev j j.isLt n hn) (prev k k.isLt n hn))
    exact ⟨U,mono f (by omega),by simpa [e] using h⟩
  | sub j k e =>
    obtain ⟨U,f,h⟩ := append T (.scalar (-1 : F))
    obtain ⟨W,g,w⟩ := append U (.mul h (f.1 _ (prev k k.isLt n hn)))
    obtain ⟨Z,b,z⟩ := append W (.add (g.1 _ (f.1 _ (prev j j.isLt n hn))) w)
    exact ⟨Z,mono (trans (trans f g) b) (by omega),by simpa [e,sub_eq_add_neg] using z⟩
  | mul j k e =>
    obtain ⟨U,f,h⟩ := dot T (n+1) _ _ (fun l hl => prev j j.isLt l (by omega))
      (fun l _ => prev k k.isLt (n-l) (by omega))
    exact ⟨U,mono f (by omega),by simpa [e,PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h⟩
  | div j k a ha unit e =>
    obtain ⟨U,f,h⟩ := dot T n _ _ same (fun l _ => prev k k.isLt (n-l) (by omega))
    obtain ⟨W,g,w⟩ := append U (.scalar a⁻¹)
    obtain ⟨Z,b,z⟩ := append W (.mul w (g.1 _ (f.1 _ (prev j j.isLt n hn))))
    obtain ⟨A,c,y⟩ := append Z (.scalar (-a⁻¹))
    obtain ⟨B,l,x⟩ := append A (.mul y (c.1 _ (b.1 _ (g.1 _ h))))
    obtain ⟨D,o,result⟩ := append B (.add (l.1 _ (c.1 _ z)) x)
    refine ⟨D, mono (trans (trans (trans (trans (trans f g) b) c) l) o) (by omega), ?_⟩
    rw [quotient_coeff _ _ _ _ ha unit e]
    exact result


private theorem block_cost (d : ℕ) :
    (∑ n ∈ Finset.range (d+1), (2*n+7)) ≤ 7*(d+1)^2 := by
  calc
    _ ≤ ∑ _n ∈ Finset.range (d+1), (7*(d+1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have := Finset.mem_range.mp hn
      omega
    _ = _ := by simp [sq]; ring

/-- All jets of all gates occur as shared nodes of a single concrete
upstream-format straight-line tape. Inputs and every field constant count. -/
theorem compile_tape (s : ℕ → Series F V) (S d : ℕ) (valid : ∀ i < S, Rule s i) :
    ∃ T : Tape F V, T.size ≤ S * (7*(d+1)^2) ∧
      ∀ i < S, ∀ n ≤ d, seen T (PowerSeries.coeff n (s i)) := by
  induction S with
  | zero => exact ⟨⟨0,fun _ => 0,by simp⟩,by simp,by simp⟩
  | succ S ih =>
    obtain ⟨T,hT,prev⟩ := ih (fun i hi => valid i (Nat.lt_succ_of_lt hi))
    obtain ⟨U,e,hs⟩ := assemble_prefix T (fun n => PowerSeries.coeff n (s S))
      (fun n => 2*n+7) (d+1) (fun n hn W inc same => coeff_step (by omega) (valid S (by omega)) W
        (fun j hj l hl => inc _ (prev j hj l hl)) same)
    refine ⟨U, ?_, ?_⟩
    · calc
        U.size ≤ T.size + ∑ n ∈ Finset.range (d+1), (2*n+7) := e.2
        _ ≤ S*(7*(d+1)^2) + 7*(d+1)^2 := Nat.add_le_add hT (block_cost d)
        _ = _ := by ring
    · intro i hi n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact e.1 _ (prev i h n hn)
      · exact hs n (by omega)

private theorem sum_nodes (T : Tape F V) (f : ℕ → P) (m : ℕ)
    (hf : ∀ i < m, seen T (f i)) :
    ∃ U, Ext T U (m+1) ∧ seen U (∑ i ∈ Finset.range m, f i) := by
  induction m with
  | zero => simpa using append T (.scalar (0 : F))
  | succ m ih =>
    obtain ⟨U,e,hs⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    obtain ⟨W,g,hw⟩ := append U (.add hs (e.1 _ (hf m (Nat.lt_succ_self _))))
    exact ⟨W,trans e g,by simpa [Finset.sum_range_succ] using hw⟩

/-- A legal regular-centered rational S-gate program supplies an actual
`Statement.Computes` witness for the endpoint of its truncated output jet,
with all subtraction, division and register sharing accounted for. -/
theorem compile_output (s : ℕ → Series F V) (S d out : ℕ)
    (valid : ∀ i < S, Rule s i) (ho : out < S) :
    Statement.Computes (∑ n ∈ Finset.range (d+1), PowerSeries.coeff n (s out))
      (S * (7*(d+1)^2) + d + 2) := by
  obtain ⟨T,hT,hs⟩ := compile_tape s S d valid
  obtain ⟨U,e,slot⟩ := sum_nodes T _ (d+1) (fun n hn => hs out ho n (by omega))
  change Nc.Computes _ _
  have h : Nc.Computes (∑ n ∈ Finset.range (d+1), PowerSeries.coeff n (s out)) U.size :=
    ⟨U.cell,U.legal,slot⟩
  apply h.mono
  have := e.2
  omega

end Amplitude.JetCompiler
