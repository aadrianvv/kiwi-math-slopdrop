import KiwiLean.R412.SearchTapeLayerColors
import KiwiLean.R412.SearchTapeTowerBudget

/-! Every stored split in a surviving layer is physically one bounded
colour row for each duplicate/vertex pair and one padding row for each
vertex. This invariant is independent of metricity or geometric success. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump
variable {X J:Type} {M t:ℕ}

def SplitRows.Dim (q:SplitRows X M) (n:ℕ):Prop:=q.names.length≤M*n ∧ q.pads.length≤n
theorem storeSplit_dim (h:0<M) (xs:List X) (col:Fin M→X→X×ℕ) (named same:Fin M→X→X→Bool×ℕ)
    (near:X→X→Bool×ℕ):(storeSplit h xs col named same near).1.Dim xs.length := by
  simp [SplitRows.Dim,storeSplit,tabKeys,gather_rows,List.length_product]

theorem drawStore_dim (h:0<M) (xs:List X) (col:Fin M→X→X×ℕ) (named same:Fin M→X→X→Bool×ℕ)
    (near small:X→X→Bool×ℕ) (p:SplitRows X M) (hp:(drawStore h xs col named same near small).1=some p):
    p.Dim xs.length := by
  unfold drawStore at hp;dsimp only at hp;split at hp
  · have e:=Option.some.inj hp;exact e ▸ storeSplit_dim h xs col named same near
  contradiction

theorem batchDraw_dim (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) (coins:Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (r:SplitRows X M)
    (H:(batchDraw hm xs root eq tag U coins d).1=some r) : r.Dim xs.length :=
  drawStore_dim hm xs _ _ _ _ _ r H

theorem firstSuccess_valid {α β:Type} (f:α→Option β×ℕ) (l:List α) (P:β→Prop)
    (H:∀j∈l,∀r,(f j).1=some r→P r) (b:β) (v:(firstSuccess f l).1=some b) :P b := by
  induction l with
  | nil=>contradiction
  | cons j l ih=>
    cases hj:(f j).1 with
    | none=>
      have t:(firstSuccess f l).1=some b:=by simpa only [firstSuccess,hj] using v
      exact ih (fun i hi=>H i (List.mem_cons_of_mem _ hi)) t
    | some a=>
      have e:a=b:=Option.some.inj (by simpa only [firstSuccess,hj] using v)
      exact e ▸ H j List.mem_cons_self a hj

theorem firstBatch_dim (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) (coins:Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (r:SplitRows X M)
    (H:(firstBatch hm xs root eq tag U coins d).1=some r):r.Dim xs.length :=
  firstSuccess_valid _ _ (fun v=>v.Dim xs.length)
    (fun i _ z=>batchDraw_dim hm xs root eq tag U (coins i) d z) r H

theorem colourPages_dim (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (keys:List (Option J)) (scale:Option J→Fraction×ℕ) (coins:Option J→Fin t→Fin M→X→Word×ℕ)
    (d:Option J→X→X→Fraction×ℕ) (rows:List (Option J×SplitRows X M))
    (H:(colourPages hm xs root eq tag keys scale coins d).1=some rows):
    rows.length=keys.length ∧ ∀v∈rows,v.2.Dim xs.length := by
  let f (i:Option J):=let v:=scale i;let q:=firstBatch hm xs root eq tag v.1 (coins i) (d i);(q.1,v.2+q.2+3)
  have V:=collectPages_present f keys rows H
  refine ⟨by simpa only [List.length_map] using congrArg List.length V.1,?_⟩
  intro p hp;exact firstBatch_dim hm xs root eq tag (scale p.1).1 (coins p.1) (d p.1) p.2 (V.2 p hp)

#print axioms firstBatch_dim
#print axioms colourPages_dim
end KiwiLean.R412.BitWork
