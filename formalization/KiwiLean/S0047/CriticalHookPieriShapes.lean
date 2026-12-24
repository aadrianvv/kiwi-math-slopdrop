import KiwiLean.S0047.CriticalHookPieriReduction
import KiwiLean.S0047.RimRows
import OAI.RepresentationTheory.Saxl.PieriRestriction

/-! The two literal conjugate hooks are exactly *all* terms of the horizontal
Pieri product from a column. This identifies the unweighted multiplicity-one
indices, not just two examples occurring in the sum. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

theorem hook_rows {N r : ℕ} (h : r<N) :
    (YoungDiagram.ofPartition (conjugateHook N r h)).rowLens =
    (r+1)::List.replicate (N-r-1) 1 := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  let w := (r+1)::List.replicate (N-r-1) 1
  change (w : Multiset ℕ).sort (· ≥ ·)=w
  apply List.mergeSort_eq_self
  apply List.pairwise_cons.mpr
  exact ⟨fun x hx=>by have := List.eq_of_mem_replicate hx;omega,by simp⟩

theorem hook_row {N r : ℕ} (h:r<N) (i : ℕ) :
    (YoungDiagram.ofPartition (conjugateHook N r h)).rowLen i =
      if i=0 then r+1 else if i<N-r then 1 else 0 := by
  rw [←readRow_rowLens,hook_rows]
  cases i with
  | zero=>rfl
  | succ i=>
    simp only [readRow,List.getElem?_cons_succ,List.getElem?_replicate,Nat.succ_ne_zero,ite_false]
    by_cases H:i<N-r-1
    · simp [H,show i+1<N-r by omega]
    · simp [H,show ¬i+1<N-r by omega]

/-- Row-interlacing and the native geometric horizontal-strip predicate coincide. -/
theorem geometric_interlace (ν μ : YoungDiagram) :
    HorizontalStrip ν μ ↔ ∀i,μ.rowLen (i+1)≤ν.rowLen i ∧ ν.rowLen i≤μ.rowLen i := by
  constructor
  · intro H i
    constructor
    · by_contra! lower
      let j:=ν.rowLen i
      have u : (i+1,j)∈μ := YoungDiagram.mem_iff_lt_rowLen.mpr lower
      have v : (i,j)∈μ := YoungDiagram.mem_iff_lt_rowLen.mpr (lower.trans_le (μ.rowLen_anti i (i+1) (by omega)))
      have x : (i,j)∉ν := fun h=>by have:=YoungDiagram.mem_iff_lt_rowLen.mp h;omega
      have y : (i+1,j)∉ν := fun h=>by have E:=YoungDiagram.mem_iff_lt_rowLen.mp h;have A:=ν.rowLen_anti i (i+1) (by omega);omega
      have wrong:=congrArg Prod.fst (H.2 _ v x _ u y rfl);simp at wrong
    · by_contra! Hlt
      have h := H.1 (YoungDiagram.mem_iff_lt_rowLen.mpr Hlt)
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp h)
  · intro H
    constructor
    · intro x hx
      exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hx).trans_le (H x.1).2)
    · rintro ⟨i,j⟩ hx nx ⟨k,l⟩ hy ny eq
      change j=l at eq
      subst l
      have downward (a b : ℕ) (ab:a<b) (hb:(b,j)∈μ) : (a,j)∈ν :=
        YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hb).trans_le
          ((μ.rowLen_anti (a+1) b ab).trans (H a).1))
      rcases lt_trichotomy i k with a|a|a
      · exact False.elim (nx (downward _ _ a hy))
      · simp [a]
      · exact False.elim (ny (downward _ _ a hx))

def hookColumn (k : ℕ) (hk:0<k) := YoungDiagram.ofPartition (conjugateHook k 0 hk)

lemma hookColumn_row {k : ℕ} (hk:0<k) (i : ℕ) :
    (hookColumn k hk).rowLen i=if i<k then 1 else 0 := by
  rw [hookColumn,hook_row]
  by_cases z:i=0 <;> simp [z,hk]

lemma rows_of_skinny (μ : YoungDiagram) (start:0<μ.colLen 0)
    (thin:∀i,μ.rowLen (i+1)≤1) : μ.rowLens=μ.rowLen 0::List.replicate (μ.colLen 0-1) 1 := by
  apply List.ext_getElem
  · simp;omega
  · intro i hi _
    rw [YoungDiagram.get_rowLens]
    cases i with
    | zero=>simp
    | succ i=>
      have hh : i+1<μ.colLen 0 := by simpa only [YoungDiagram.length_rowLens] using hi
      have pos:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hh)
      have := thin i
      simp only [List.getElem_cons_succ,List.getElem_replicate]
      omega

/-- Exact row classification for all fixed sizes where the input column is nonempty. -/
theorem column_pieri_indices {N r : ℕ} (h:r<N) (μ:YoungDiagram) (deg:μ.card=N) :
    HorizontalStrip (hookColumn (N-r) (by omega)) μ ↔
      μ=YoungDiagram.ofPartition (conjugateHook N r h) ∨
        (0<r ∧ μ=YoungDiagram.ofPartition (conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h))) := by
  rw [geometric_interlace]
  simp only [hookColumn_row]
  constructor
  · intro H
    have low : N-r≤μ.colLen 0 := by
      have e:= (H (N-r-1)).2
      rw [ite_eq_left (show N-r-1<N-r by omega)] at e
      have h1:=YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (show 0<μ.rowLen (N-r-1) by omega))
      omega
    have high : μ.colLen 0≤N-r+1 := by
      have e:=(H (N-r)).1
      rw [ite_eq_right (lt_irrefl _)] at e
      by_contra! hh
      have h1:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hh)
      omega
    have thin (i : ℕ) : μ.rowLen (i+1)≤1 := (H i).1.trans (by split <;> omega)
    have rows:=rows_of_skinny μ (by omega) thin
    have area : μ.rowLen 0+(μ.colLen 0-1)=N := by
      simpa only [rows,deg,List.sum_cons,List.sum_replicate_nat,Nat.mul_one] using μ.sum_rowLens_eq_card
    have extrows {ν:YoungDiagram} (e:μ.rowLens=ν.rowLens) : μ=ν :=
      by apply YoungDiagram.equivListRowLens.injective;exact Subtype.ext e
    by_cases exactHeight : μ.colLen 0=N-r
    · left;apply extrows;rw [rows,hook_rows,exactHeight];congr 1;omega
    · right
      have positive : 0<μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (show 0<μ.colLen 0 by omega))
      refine ⟨by omega,extrows ?_⟩
      have hwidth : μ.rowLen 0=r-1+1 := by omega
      have hheight : μ.colLen 0-1=N-(r-1)-1 := by omega
      rw [rows,hook_rows,hwidth,hheight]
  · rintro (E | ⟨positive,E⟩) i
    · simp only [E,hook_row]
      constructor <;> split_ifs <;> first | contradiction | omega
    · have hpre : N-(r-1)=N-r+1 := by omega
      simp only [E,hook_row,hpre]
      constructor <;> split_ifs <;> first | contradiction | omega

#print axioms column_pieri_indices
end
end KiwiLean.S0047.CriticalHook
