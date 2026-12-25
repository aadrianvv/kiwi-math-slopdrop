import KiwiLean.S0047.EnlargedRealPaletteAssembly
import KiwiLean.S0047.EnlargedGenuineDummyPacket
import KiwiLean.S0047.EnlargedTwelveMarkedSigned
import KiwiLean.S0047.EnlargedTenSignedBand
import KiwiLean.S0047.EnlargedTwelveColumnChain
import KiwiLean.S0047.StaircaseCyclicInduction

/-! A direct signed transfer for the short prefixes at indices ten and twelve.
The regular level is needed only for the chosen bottom. At ten this is
always eight. The transfer uses the full palette and reserved-column
restoration from EnlargedAdaptiveLedger, with no borrowed leading columns. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape Shape.ArmPacket ShortTail Greedy Finset
open Contraction TwelveResidual

theorem ColumnLR.counts_from_matrix {w : ℕ} (V : ℕ → Fin w → ℕ) (o : ℕ) (ds : List ℕ)
    (H : ∀ i : Fin ds.length, (∑ j, V (o+i.val) j) = ds.get i) : Counts V o ds := by
  induction ds generalizing o with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · simpa only [Fin.val_zero,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero]
        using H (0 : Fin (x::xs).length)
    · apply ih
      intro i
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm] using H i.succ

set_option maxHeartbeats 600000 in
theorem ColumnLR.signed_short_columns_of_arm {m k r a b B : ℕ} (μ : YoungDiagram)
    (hm : 10 ≤ m) (kl : 8 ≤ k) (ku : k ≤ m-2)
    (reg : Cut.CyclicRegularLevel k)
    (pre raw ys : List ℕ) (one : 3 ≤ a) (two : 2 ≤ b)
    (full : a::b::(pre++raw) = μ.transpose.rowLens)
    (budget : B+5+deleted r raw = (staircase k).card+r%2) (pos : r%2 ≤ deleted r raw)
    (F : Fits ys ((skipColumn raw (paritySkip r)).map (min 4)))
    (U : ∀ i ∈ ys, i ≤ 4)
    (someArm : SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys))
    (cuts : let xs := skipColumn raw (paritySkip r)
            allCuts (Demand.palette m k r) ((a-3)::(b-2)::pre) xs ys (remain xs ys) B) :
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ := by
  let top := (a-3)::(b-2)::pre
  let xs := skipColumn raw (paritySkip r)
  let L := slots top xs ys
  let z := deleted r raw
  let ds := Demand.palette m k r
  let σ := armShape (r/2) (1+r%2)
  let D := 2*m+2*r+10+(staircase k).colLen 0+σ.colLen 0+(hAdd (staircase k) σ).colLen 0
  obtain ⟨V,dem,cap,sat,waste⟩ := Medium.pack_lists ds.get top xs ys cuts.1
    (by rw [Demand.sum_get];exact cuts.2.1) cuts.2.2
  have len : 2 ≤ L.length := by simp [L,slots,top,List.length_zip]; omega
  have front (i : Fin L.length) (h : i.val < 2) : (L.get i).2 = 0 := by
    obtain ⟨i,hi⟩ := i
    change i < 2 at h
    interval_cases i <;> rfl
  obtain ⟨fst,snd,allow⟩ := slot_parts top xs ys F
  have room : 2*σ.colLen 0 ≤ k+1 := by have H : σ.colLen 0 ≤ 2 := twoRow_height ..; omega
  have start : ∀ p, Masked (bottomLetters k D) (hAdd (staircase k) σ)
      (layout (bottomReal z (r%2) L V)) p := by
    rw [packed_initial_layout L V len sat front,snd,padded_short ys top.length U]
    exact signed_bottom_from_packing L V len sat waste budget pos reg σ _
      someArm room (by dsimp only [D];omega)
        (by dsimp only [D];omega) (by dsimp only [D];omega)
  have hits : Counts (bitsOf V) 0 ds := by
    apply counts_from_matrix
    intro i
    simpa only [Nat.zero_add,bits_mass] using dem i
  have actual := entire_signed_palette (m:=m) (k:=k) (r:=r) (by omega) (by omega) ku
    (by dsimp only [D];omega) _ _ _ (bits_bound V) (bits_zero V) hits start
  have partition := loads_partition L V pos cap (fun j => allow _ (List.get_mem ..))
  have restore : layout (targetReal z L) = μ := by
    unfold targetReal
    have cols : List.ofFn (fun j : Fin L.length => (L.get j).1) = L.map Prod.fst :=
      List.ofFn_getElem_eq_map L Prod.fst
    rw [front_layout _ _ len,cols,fst,←original_columns μ,←full]
    apply eq_of_rows
    intro i
    by_cases odd : r%2 = 1
    · cases e : raw <;>
        simp [top,xs,z,e,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
          List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]; omega
    · simp [top,xs,z,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
        List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]
  rw [←restore,←partition]
  exact actual

theorem ColumnLR.signed_short_columns {m k r a b B : ℕ} (μ : YoungDiagram)
    (hm : 10 ≤ m) (kl : 8 ≤ k) (ku : k ≤ m-2)
    (reg : Cut.CyclicRegularLevel k) (seeds : ShortArmSeeds)
    (pre raw ys : List ℕ) (one : 3 ≤ a) (two : 2 ≤ b)
    (full : a::b::(pre++raw) = μ.transpose.rowLens)
    (budget : B+5+deleted r raw = (staircase k).card+r%2) (pos : r%2 ≤ deleted r raw)
    (F : Fits ys ((skipColumn raw (paritySkip r)).map (min 4))) (M : ys.sum = r)
    (U : ∀ i ∈ ys, i ≤ 4) (P : r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0)
    (cuts : let xs := skipColumn raw (paritySkip r)
            allCuts (Demand.palette m k r) ((a-3)::(b-2)::pre) xs ys (remain xs ys) B) :
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ := by
  exact signed_short_columns_of_arm μ hm kl ku reg pre raw ys one two full budget pos F U
    (arm_of_load seeds ys M U P).2 cuts

theorem TwelveResidual.columns_of_levels (r : ℕ) (eight : Cut.CyclicRegularLevel 8)
    (nine : Cut.CyclicRegularLevel 9) (seeds : ShortArmSeeds) : ColumnsSupport r := by
  rintro μ ⟨k,a,b,B,pre,raw,ys,kl,ku,one,two,full,budget,pos,F,M,U,P,cuts⟩
  exact signed_short_columns μ (by decide : 10 ≤ 12) kl ku (Cut.regular_from_eight_nine
    eight nine k kl) seeds pre raw ys one two full budget pos F M U P cuts

theorem TenWide.direct_of_level {r : ℕ} {μ : YoungDiagram} (eight : Cut.CyclicRegularLevel 8)
    (seeds : ShortArmSeeds) (D : TenWide.Direct μ r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨a,b,B,pre,raw,ys,one,two,_,full,budget,pos,F,M,U,P,cuts⟩ := D
  exact signed_short_columns μ (by decide : 10 ≤ 10) (by decide) (by decide) eight seeds
    pre raw ys one two full budget pos F M U P cuts

#print axioms TwelveResidual.columns_of_levels
#print axioms TenWide.direct_of_level
end
end KiwiLean.S0047
