import KiwiLean.S0047.EnlargedRealPaletteAssembly
import KiwiLean.S0047.EnlargedLiteralPackingTarget
import KiwiLean.S0047.EnlargedDenseMasked
import KiwiLean.S0047.BalancedArmCertifiedSeeds
import KiwiLean.S0047.BaseCoverAllRegular
import KiwiLean.S0047.LargeWitness
/-! Dense orientation at every large index: the returned Hall allocation
constructs both signed constituents of the actual enlarged source at the
input partition itself. No unspecified LR constituent or small base remains. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket Contraction Finset
open scoped BigOperators

lemma counts_of_each {w:ℕ} (V:ℕ→Fin w→ℕ) (o:ℕ) (ds:List ℕ)
    (H:∀i:Fin ds.length,(∑j,V (o+i.val) j)=ds.get i):Counts V o ds:=by
  induction ds generalizing o with
  | nil=>trivial
  | cons x xs ih=>
    constructor
    · simpa only [Fin.val_zero,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero] using H (0:Fin (x::xs).length)
    · apply ih
      intro i;have X:=H i.succ
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using X

theorem both_of_dense {m r h₁ h₂:ℕ} (μ:YoungDiagram) (hm:22≤m) (R:r≤Medium.radius m)
    (area:μ.card=(staircase m).card+2*r)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂)
    (notBand:¬r≤bigPairRoom ((h₁-3)::(h₂-2)::pre)):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
  let top:=(h₁-3)::(h₂-2)::pre;let σ:=armShape (r/2) (1+r%2);let z:=deleted r l
  obtain ⟨k,ku,kl,H⟩:=(all_index_dense_or_band μ hm R area pre leading one two).resolve_left notBand
  obtain ⟨B,hB,ys,F,E,young,par,V,demand,capacity,filled,waste⟩:=H
  let L:=slots top tail ys;let ds:=Demand.palette m k r
  let D:=2*m+2*r+10+(staircase k).colLen 0+σ.colLen 0+(hAdd (staircase k) σ).colLen 0
  have twoL:2≤L.length:=by simp [L,slots,top,List.length_zip];omega
  have zero (i:Fin L.length) (hi:i.val<2):(L.get i).2=0:=by
    obtain ⟨i,hi'⟩:=i;change i<2 at hi
    interval_cases i <;>rfl
  have allow (i:Fin L.length):(L.get i).2≤(L.get i).1:=(slot_parts top tail ys F).2.2 _ (List.get_mem ..)
  have zpos:r%2≤z:=genuine_designated_column μ hm area ((two_reserved_gate μ pre leading one two).resolve_left notBand)
  obtain ⟨_,S⟩:=arm_of_load checkedShortArmSeeds ys E young par
  have room:2*σ.colLen 0≤k+1:=by have J:σ.colLen 0≤2:=twoRow_height ..;omega
  have start:∀ p,Masked (bottomLetters k D) (hAdd (staircase k) σ) (layout (bottomReal z (r%2) L V)) p:=by
    rw [packed_initial_layout L V twoL filled zero,(slot_parts top tail ys F).2.1,padded_short ys _ young]
    exact signed_bottom_from_packing L V twoL filled waste hB zpos (BaseCert.all_regular_staircases k ku) σ _ S room
      (by dsimp only [D];omega) (by dsimp only [D];omega) (by dsimp only [D];omega)
  have CC:Counts (bitsOf V) 0 ds:=by
    apply counts_of_each;intro i
    simpa only [Nat.zero_add,bits_mass] using demand i
  have P:=entire_signed_palette (m:=m) (k:=k) (r:=r) (by omega) (by omega) kl (by dsimp only [D];omega)
    (bottomReal z (r%2) L V) (bitsOf V) 0 (bits_bound V) (bits_zero V) CC start
  have arrays:(fun j=>bottomReal z (r%2) L V j+blockLoad (bitsOf V) 0 ds.length j+extra 0 r j)=targetReal z L:=
    loads_partition L V zpos capacity allow
  have out:layout (targetReal z L)=μ:=literal_target μ pre ys leading one two F
  have eq:= (congrArg layout arrays).trans out
  exact eq ▸ P
#print axioms both_of_dense
end
end KiwiLean.S0047.ColumnLR

