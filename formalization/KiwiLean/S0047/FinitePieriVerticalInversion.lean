import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-! A direct, small proof of the signed inverse of horizontal interlacing.
It holds for every finite row length, every abelian group of test values and
every chosen finite support. No symmetric-function creation operator is needed. -/
namespace KiwiLean.S0047.BlockSkew.Pieri
open Finset
variable {A : Type*} [AddCommGroup A]

/-- Row lists padded to a common length; the first large row bounds the first entry. -/
def Below : ℕ → List ℕ → Prop
  | _, [] => True
  | u, x::xs => x≤u ∧ Below x xs

/-- Gate `tau_i ≤ nu_i ≤ tau_(i-1)`, with the large row as sentinel at i=0. -/
def gate (a : A) : ℕ → List ℕ → List ℕ → A
  | _, [], [] => a
  | u, v::vs, t::ts => if t≤v ∧ v≤u then gate a t vs ts else 0
  | _, _, _ => 0

/-- Alternating over removals of at most one cell per row. Non-partitions
among intermediate tags cause no problem: they interlace no output list. -/
def vertical : List ℕ → (List ℕ→A) → A
  | [], f => f []
  | 0::xs, f => vertical xs (fun v => f (0::v))
  | (x+1)::xs, f => vertical xs (fun v => f ((x+1)::v)) - vertical xs (fun v => f (x::v))

@[simp] theorem vertical_zero (v : List ℕ) : vertical v (fun _ => (0:A))=0 := by
  induction v with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [vertical,ih]

/-- At the first strictly changed row, keeping or deleting the last cell
has opposite sign and precisely the same lower gate. -/
theorem vertical_gate (v t : List ℕ) (u : ℕ) (hv : Below u v) (a : A) :
    vertical v (fun q => gate a u q t) = if v=t then a else 0 := by
  induction v generalizing u t with
  | nil => cases t <;> simp [vertical,gate]
  | cons x xs ih =>
    obtain ⟨xu,hxs⟩:=hv
    cases t with
    | nil => cases x <;> simp [vertical,gate]
    | cons y ys =>
      cases x with
      | zero =>
        cases y with
        | zero => simpa [vertical,gate] using ih ys 0 hxs
        | succ y => simp [vertical,gate]
      | succ x =>
        rcases lt_trichotomy y (x+1) with hy|rfl|hy
        · have yl : y≤x := by omega
          have ysuc : y≤x+1 := by omega
          have xu' : x≤u := by omega
          have ne : x+1≠y := by omega
          simp [vertical,gate,yl,ysuc,xu,xu',ne]
        · have notle : ¬ x+1≤x := by omega
          simpa [vertical,gate,xu,notle] using ih ys (x+1) hxs
        · have no : ¬y≤x+1 := by omega
          have no' : ¬y≤x := by omega
          have ne : x+1≠y := by omega
          simp [vertical,gate,no,no',ne]

theorem vertical_sum {ι : Type*} (s : Finset ι) (v : List ℕ) (f : ι→List ℕ→A) :
    vertical v (fun q => ∑i∈s, f i q) = ∑i∈s, vertical v (f i) := by
  induction v generalizing f with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => exact ih (fun i z => f i (0::z))
    | succ x =>
      change vertical xs (fun q => ∑i∈s, f i ((x+1)::q)) - vertical xs (fun q => ∑i∈s, f i (x::q))
        = ∑i∈s, (vertical xs (fun q => f i ((x+1)::q)) - vertical xs (fun q => f i (x::q)))
      rw [ih,ih,Finset.sum_sub_distrib]

/-- The coefficient of the selected tail can be recovered in a single finite
alternating sum. The available support need not contain every partition. -/
theorem exact_pieri_inverse (s : Finset (List ℕ)) (v : List ℕ) (u : ℕ) (hv : Below u v)
    (f : List ℕ→A) :
    vertical v (fun q => ∑ t∈s, gate (f t) u q t) = if v∈s then f v else 0 := by
  rw [vertical_sum]
  simp only [vertical_gate _ _ _ hv,Finset.sum_ite_eq]

theorem gate_zero_of_mass (u : ℕ) (v t : List ℕ) (a : A) (h : v.sum<t.sum) :
    gate a u v t=0 := by
  induction v generalizing u t with
  | nil => cases t <;> simp_all [gate]
  | cons x v ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      simp only [gate]
      split
      · next h' =>
          exact ih y t (by simp only [List.sum_cons] at h; omega)
      · rfl

theorem vertical_zero_of_mass (v : List ℕ) (f : List ℕ→A)
    (h : ∀ q, q.sum≤v.sum → f q=0) : vertical v f=0 := by
  induction v generalizing f with
  | nil => exact h [] le_rfl
  | cons x v ih =>
    cases x with
    | zero =>
      apply ih (fun q => f (0::q))
      intro q hq
      exact h (0::q) (by simpa only [List.sum_cons,zero_add] using hq)
    | succ x =>
      have A' : vertical v (fun q => f ((x+1)::q))=0 := ih _ (fun q hq =>
        h _ (by simp only [List.sum_cons]; omega))
      have B' : vertical v (fun q => f (x::q))=0 := ih _ (fun q hq =>
        h _ (by simp only [List.sum_cons]; omega))
      simp only [vertical,A',B',sub_self]

theorem below_mono {l u : ℕ} (e : l≤u) (v : List ℕ) (hv : Below l v) :
    Below u v := by
  cases v with
  | nil => trivial
  | cons x xs => exact ⟨le_trans hv.1 e,hv.2⟩

/-- Unsorted intermediate tags introduced by the independent coordinate
choices contribute zero; no silent projection to partitions is required. -/
theorem gate_nonzero_sorted (u : ℕ) (v t : List ℕ) (a : A) (hn : gate a u v t≠0) :
    Below u v ∧ Below u t ∧ v.length=t.length ∧ t.sum≤v.sum := by
  induction v generalizing u t with
  | nil =>
    cases t with
    | nil => exact ⟨trivial,trivial,rfl,le_rfl⟩
    | cons h t => exact False.elim (hn rfl)
  | cons x v ih =>
    cases t with
    | nil => exact False.elim (hn rfl)
    | cons y t =>
      by_cases good : y≤x ∧ x≤u
      · have tail : gate a y v t≠0 := by simpa only [gate,ite_eq_left good] using hn
        obtain ⟨A',B',L,S⟩:=ih y t tail
        exact ⟨⟨good.2,below_mono good.1 v A'⟩,⟨good.1.trans good.2,B'⟩,
          by simp only [List.length_cons,L],by simp only [List.sum_cons];omega⟩
      · exact False.elim (hn (by simp only [gate,ite_eq_right good]))

/-- The true first row of the large partition is n−|t| and therefore depends
on the output. It may be small at shapes with a long tail, but for precisely
those shapes the whole alternating sum vanishes by ordinary box counting. -/
theorem vertical_gate_first_row (n : ℕ) (v t : List ℕ) (hv : Below v.sum v)
    (hn : 2*v.sum≤n) (a : A) :
    vertical v (fun q => gate a (n-t.sum) q t) = if v=t then a else 0 := by
  by_cases h : v.sum<t.sum
  · have ne : v≠t := fun e => (lt_irrefl _) (e ▸ h)
    rw [ite_eq_right ne]
    exact vertical_zero_of_mass v _ fun q hq => gate_zero_of_mass _ _ _ a (lt_of_le_of_lt hq h)
  · exact vertical_gate _ _ _ (below_mono (by omega : v.sum≤n-t.sum) v hv) a

/-- Finite vertical-strip subtraction with the *actual* first
row. The factorization is used for exchanged Specht prices, not an external
symmetric-functions identity. -/
theorem first_row_pieri_inverse (n : ℕ) (s : Finset (List ℕ)) (v : List ℕ)
    (hv : Below v.sum v) (hn : 2*v.sum≤n) (f : List ℕ→A) :
    vertical v (fun q => ∑ t∈s, gate (f t) (n-t.sum) q t) = if v∈s then f v else 0 := by
  rw [vertical_sum]
  simp only [vertical_gate_first_row _ _ _ hv hn,Finset.sum_ite_eq]

#print axioms vertical_gate
#print axioms exact_pieri_inverse
#print axioms first_row_pieri_inverse
end KiwiLean.S0047.BlockSkew.Pieri
