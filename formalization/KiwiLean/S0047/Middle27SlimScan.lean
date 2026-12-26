import KiwiLean.S0047.PackedEnumeration
import KiwiLean.S0047.FiniteNearRow

namespace KiwiLean.S0047.FiniteCore.Slim27.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 500000
def see (l : List ℕ) (i : ℕ) := l.countP (fun n => decide (i < n))

def profile (l : List ℕ) (h : ℕ) := (List.range h).map (see l)

def Peak (l : List ℕ) (h : ℕ) : Prop := h ∈ l ∧ ∀ j ∈ l, j ≤ h

instance (l : List ℕ) (h : ℕ) : Decidable (Peak l h) := by unfold Peak;infer_instance

abbrev Hint := ℕ × ℕ × List (ℕ×ℕ)

def suffixes (n x y : ℕ) :=
  (quickPartitionRows (n-x-y) y).filter (fun l => 5 ≤ l.length)

def scan (p : List ℕ → Hint → Bool) : List (List ℕ) → List Hint → Bool
  | [], _ => true
  | _::_, [] => false
  | l::ls, h::hs => p l h && scan p ls hs

theorem suffix_mem {μ : YoungDiagram} {n x y : ℕ} {l : List ℕ}
    (area : μ.card = n) (height : 7 ≤ μ.colLen 0) (rows : μ.rowLens = x::y::l) :
    l ∈ suffixes n x y := by
  have E := rowLens_in_partitionRows μ
  rw [area,rows,mem_partitionRows] at E
  obtain ⟨size,sort,pos⟩ := E
  have len := congrArg List.length rows
  simp only [length_rowLens,List.length_cons] at len
  simp only [List.sum_cons] at size
  simp only [List.sortedGE_iff_pairwise,List.pairwise_cons] at sort
  refine List.mem_filter.mpr ⟨?_,by exact decide_eq_true (by omega)⟩
  rw [quickPartitionRows_eq,mem_partitionRows]
  exact ⟨by omega,List.sortedGE_iff_pairwise.mpr sort.2.2,fun j hj=>
    ⟨(pos j (by simp [hj])).1,sort.2.1 j hj⟩⟩

theorem scan_sound {p : List ℕ → Hint → Bool} {ls : List (List ℕ)} {hs : List Hint}
    (ok : scan p ls hs = true) {l : List ℕ} (mem : l ∈ ls) :
    ∃ h, p l h = true := by
  induction ls generalizing hs with
  | nil => simp at mem
  | cons a ls ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [scan,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨h,ok.1⟩
      exact ih ok.2 mem

theorem profile_eq {l : List ℕ} {h : ℕ} (H : Peak l h) :
    (columnShape l).rowLens = profile l h := by
  have criterion (i : ℕ) : i < (columnShape l).colLen 0 ↔ 0 < see l i := by
    rw [←mem_iff_lt_colLen,mem_iff_lt_rowLen,columnShape_rowLen]
    rfl
  have A : (columnShape l).colLen 0 = h := by
    apply Nat.le_antisymm
    · have E : see l h = 0 := by
        apply List.countP_eq_zero.mpr
        intro j hj
        simp [H.2 j hj]
      exact Nat.le_of_not_gt (fun U => (Nat.ne_of_gt ((criterion _).mp U)) E)
    apply Nat.le_of_not_gt
    intro lt
    have B : see l ((columnShape l).colLen 0) = 0 :=
      Nat.eq_zero_of_not_pos (fun U=>Nat.lt_irrefl _ ((criterion _).mpr U))
    have C := List.countP_eq_zero.mp B h H.1
    simp [lt] at C
  have S : (columnShape l).rowLen = see l := funext (fun i=>columnShape_rowLen ..)
  unfold YoungDiagram.rowLens profile
  rw [A,S]


#print axioms suffix_mem
#print axioms scan_sound
#print axioms profile_eq
end
end KiwiLean.S0047.FiniteCore.Slim27.Seven
