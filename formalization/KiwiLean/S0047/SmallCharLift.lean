import KiwiLean.S0047.FiniteTenSpectrum
import KiwiLean.S0047.SparseMN
import KiwiLean.S0047.SpechtRowCharacter
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl TauCeti

abbrev RowEvaluator := List ℕ → List ℕ → ℤ

def RowEvaluatorCorrect (N : ℕ) (F : RowEvaluator) : Prop :=
  ∀ c u, c.sum ≤ N → c ∈ partitionRows c.sum c.sum → u ∈ partitionRows c.sum c.sum → F u c = mnRows u c

/-- Extend a verified dense seed with one sparse rim layer, without populating a new table. -/
def liftChar (N : ℕ) (F : RowEvaluator) (u c : List ℕ) : ℤ :=
  if c.sum ≤ N then F u c else match c with
    | [] => if u=[] then 1 else 0
    | _::s => ∑ v ∈ sparseLower u s.sum, rowRimWeight u v * F v s

theorem liftChar_correct {N : ℕ} {F : RowEvaluator} (hF : RowEvaluatorCorrect N F) :
    RowEvaluatorCorrect (N+1) (liftChar N F) := by
  intro c u hn hc hu
  by_cases hb : c.sum ≤ N
  · simpa only [liftChar,ite_eq_left hb] using hF _ _ hb hc hu
  rw [liftChar.eq_def,ite_eq_right hb]
  cases c with
  | nil => simp at hb
  | cons k s =>
    have h := (mem_partitionRows _ _ _).mp hc
    have hk := (h.2.2 k List.mem_cons_self).1
    have hs : s.sum ≤ N := by simp only [List.sum_cons] at hn; omega
    have hc' : s ∈ partitionRows s.sum s.sum := (mem_partitionRows _ _ _).mpr
      ⟨rfl,(List.sortedGE_cons.mp h.2.1).2,fun x hx =>
        ⟨(h.2.2 x (List.mem_cons_of_mem k hx)).1,List.le_sum_of_mem hx⟩⟩
    rw [mnRows_eq_sparse _ _ _ (by simpa only [List.sum_cons] using (mem_partitionRows _ _ _).mp hu)]
    exact sum_congr rfl fun v hv => congrArg (rowRimWeight u v * ·) (hF _ _ hs hc'
      ((mem_partitionRows _ _ _).mpr (mem_filter.mp hv).2.1))

def smallChar : ℕ → RowEvaluator
  | 0 => tenChar
  | j+1 => liftChar (10+j) (smallChar j)

theorem smallChar_correct (j : ℕ) : RowEvaluatorCorrect (10+j) (smallChar j) := by
  induction j with
  | zero => exact fun _ _ h hc hu => tenChar_eq_mnRows h hc hu
  | succ j ih => exact liftChar_correct ih

theorem RowEvaluatorCorrect.genuine {N n : ℕ} {F : RowEvaluator} (h : RowEvaluatorCorrect N F)
    (hn : n ≤ N) {μ : YoungDiagram} (t : Tableau n μ) (g : Equiv.Perm (Fin n)) :
    (F μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) = (spechtRep t).character g := by
  let p := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have he : p.parts = g.partition.parts := parts_partitionEquivConjClasses_symm_mk n g
  let c := g.partition.parts.sort (· ≥ ·)
  have ec : (ofPartition p).rowLens=c := by simp only [c,rowLens_ofPartition_eq_sort_parts,he]
  have hs : c.sum=n := by rw [←ec,sum_rowLens_eq_card,card_ofPartition]
  have hc : c ∈ partitionRows c.sum c.sum := by
    rw [hs,←ec]; simpa only [card_ofPartition] using rowLens_in_partitionRows (ofPartition p)
  have hμ : μ.card=n := by simpa using (Fintype.card_congr t).symm
  have hu : μ.rowLens ∈ partitionRows c.sum c.sum := by rw [hs,←hμ]; exact rowLens_in_partitionRows μ
  rw [show F μ.rowLens (g.partition.parts.sort (· ≥ ·))=mnRows μ.rowLens c from h c _ (hs ▸ hn) hc hu]
  exact mnRows_eq_OAI_character t g
#print axioms smallChar_correct
#print axioms RowEvaluatorCorrect.genuine
end KiwiLean.S0047
