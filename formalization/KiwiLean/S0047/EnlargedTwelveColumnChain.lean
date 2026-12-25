import KiwiLean.S0047.EnlargedTwelvePieri
import KiwiLean.S0047.EnlargedLiteralPackingTarget

/-! The integral direct packing gives a regular bottom of the precise
staircase size and an actual chain of one-row additions to the target.
This specializes the slot restoration in EnlargedAdaptiveFinalMap. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape Shape.ArmPacket ShortTail Greedy Finset

def ArmTarget (r : ℕ) (υ : YoungDiagram) : Prop :=
  υ.card = r ∧ υ.colLen 0 ≤ 4 ∧
  ∃ ys : List ℕ, υ = columnShape ys ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0)

theorem arm_support {r : ℕ} {υ : YoungDiagram} (A : ArmTarget r υ) (S : ShortArmSeeds) :
    SomeSign (armShape (r/2) (1+r%2)) υ := by
  obtain ⟨_,_,ys,E,M,U,P⟩ := A
  rw [E,pile_short ys U]
  exact (arm_of_load S ys M U P).2

def ColumnChain (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (k : ℕ) (τ υ ν : YoungDiagram), 8 ≤ k ∧ k ≤ 10 ∧
    τ.card = (staircase k).card ∧ Cut.RegularCyclicShape k τ ∧ ArmTarget r υ ∧
    PieriChain (hAdd τ υ) ν (Demand.palette 12 k r) ∧ Pieri ν μ (r%2)

private theorem restore {r a b : ℕ} (μ : YoungDiagram) (pre raw ys : List ℕ)
    (full : a::b::(pre++raw) = μ.transpose.rowLens) (one : 3 ≤ a) (two : 2 ≤ b)
    (F : Fits ys ((skipColumn raw (paritySkip r)).map (min 4))) :
    let top := (a-3)::(b-2)::pre
    let L := slots top (skipColumn raw (paritySkip r)) ys
    layout (targetReal (deleted r raw) L) = μ := by
  intro top L
  have P : L.map Prod.fst = top++skipColumn raw (paritySkip r) := (slot_parts _ _ _ F).1
  have length : 2 ≤ L.length := by
    have M := congrArg List.length P
    simp only [List.length_map,List.length_append,top,List.length_cons] at M; omega
  have cols : List.ofFn (fun j : Fin L.length => (L.get j).1) = L.map Prod.fst :=
    List.ofFn_getElem_eq_map L Prod.fst
  unfold targetReal
  rw [front_layout _ _ length,cols,P,←original_columns μ,←full]
  apply eq_of_rows
  intro i
  by_cases odd : r%2 = 1
  · cases e : raw <;>
      simp [top,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
        List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]; omega
  · simp [top,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
      List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]

theorem column_chain {μ : YoungDiagram} {r : ℕ} (D : packedColumns μ r) : ColumnChain μ r := by
  obtain ⟨k,a,b,B,pre,raw,ys,kl,ku,one,two,full,budget,pos,F,M,U,P,V,dem,cap,sat,waste⟩ := D
  let top := (a-3)::(b-2)::pre
  let xs := skipColumn raw (paritySkip r)
  let L := slots top xs ys
  let z := deleted r raw
  let ds := Demand.palette 12 k r
  let τ := columnShape (restoreBottom (z-r%2) (dummyLoads L V))
  let bot := bottomReal z (r%2) L V
  let last := fun j => bot j + blockLoad (bitsOf V) 0 ds.length j
  have len : 2 ≤ L.length := by simp [L,slots,top,List.length_zip]; omega
  have front (i : Fin L.length) (h : i.val < 2) : (L.get i).2 = 0 := by
    obtain ⟨i,hi⟩ := i
    change i < 2 at h
    interval_cases i <;> rfl
  obtain ⟨_,snd,allow⟩ := slot_parts top xs ys F
  have init : layout bot = hAdd τ (columnShape ys) := by
    rw [show bot = bottomReal z (r%2) L V from rfl,packed_initial_layout L V len sat front,snd,
      padded_short ys top.length U,pile_short ys U]
  obtain ⟨size,reg,_⟩ := actual_dummy_shape L V len sat waste budget pos
  refine ⟨k,τ,columnShape ys,layout last,kl,ku,size,reg,?_,?_,?_⟩
  · exact ⟨(columnShape_card _).trans M,columnShape_height ys 4 U,ys,rfl,M,U,P⟩
  · rw [←init]
    exact read_matrix bot (bitsOf V) ds (bits_bound V) (fun i => (bits_mass V i).trans (dem i))
  · have E : (fun j => last j+token r j) = targetReal z L :=
      loads_partition L V pos cap (fun j => allow _ (List.get_mem ..))
    have R := parity_strip last r
    rw [E,restore μ pre raw ys full one two F] at R
    exact R

#print axioms column_chain
end
end KiwiLean.S0047.TwelveResidual
