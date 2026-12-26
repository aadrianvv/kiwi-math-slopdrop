import KiwiLean.S0047.FiniteTwistTransfer
import KiwiLean.S0047.FiniteRadiusDonor

/-! A pair of allocations at each degree. The two top columns use a
single slot colour for width two and independent colours above it. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 1500000

def width (n : ℕ) : ℕ :=
  if n = 47 ∨ n = 51 ∨ n = 56 ∨ 60 ≤ n then 5
  else if n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 33 ∨ n = 34 ∨ 38 ≤ n then 4
  else 3

def Small (n x y : ℕ) : Prop :=
  x ≤ width n ∧ (28 ≤ n ∨ x ≠ 2 ∨ y ≠ 2)

instance (n x y : ℕ) : Decidable (Small n x y) := by unfold Small;infer_instance

structure Scheme where
  index : Fin 55
  pair : Frame
  split : Frame

namespace Scheme

def useAt (s : Scheme) (x : ℕ) : Frame := if x=2 then s.pair else s.split

def Accepts (s : Scheme) (x y : ℕ) : Prop :=
  let f := s.useAt x
  Budget f.ds f.extra.sum x y

instance (s : Scheme) (x y : ℕ) : Decidable (s.Accepts x y) := by
  unfold Accepts
  dsimp only
  infer_instance

def Tested (s : Scheme) : Prop :=
  s.pair.upper.length < 2 ∧ s.split.upper.length < 3 ∧
  ∀ x ∈ List.range (width (s.index.val+10)+1), ∀ y ∈ List.range (x+1),
    2 ≤ x → 1 ≤ y → Small (s.index.val+10) x y → s.Accepts x y

instance (s : Scheme) : Decidable s.Tested := by unfold Tested;infer_instance

def Valid (s : Scheme) : Prop := s.pair.Good s.index ∧ s.split.Good s.index ∧ s.Tested

def Hit (s : Scheme) (rows : List ℕ) : Prop :=
  match rows with
  | x::y::xs =>
    let f := s.useAt x
    Small (s.index.val+10) x y ∨ s.Accepts x y ∨ Rank f.ds f.extra.sum x y xs
  | _ => False

instance (s : Scheme) (rows : List ℕ) : Decidable (s.Hit rows) := by
  match rows with
  | x::y::xs => unfold Hit;dsimp only;infer_instance
  | [] | [_] => exact isFalse id

theorem signed {s : Scheme} (valid : s.Valid) {μ : YoungDiagram}
    (area : μ.card = s.index.val+10) (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0)
    (test : s.Hit μ.rowLens) : Both (finiteSource s.index) μ := by
  obtain ⟨pair,split,P,Q,T⟩ := valid
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
  let xs := (List.range k).map (fun i => μ.rowLen (2+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::xs := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have H : (s.useAt (μ.rowLen 0)).Good s.index := by
    unfold useAt
    split <;> assumption
  have A : (s.useAt (μ.rowLen 0)).upper.length < slimA (μ.rowLen 0) := by
    unfold useAt slimA
    split <;> assumption
  apply Frame.transfer H area height rows wide A
  rw [rows] at test
  rcases test with U|U|U
  · have L := μ.rowLen_anti 0 1 (by decide)
    have Y : 1 ≤ μ.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
    exact Or.inr (T _ (List.mem_range.mpr (Nat.lt_succ_iff.mpr U.1)) _ (List.mem_range.mpr
      (Nat.lt_succ_iff.mpr L)) wide Y U)
  · exact Or.inr U
  exact Or.inl U

#print axioms signed
end Scheme
end
end KiwiLean.S0047.FiniteCore.Twist
