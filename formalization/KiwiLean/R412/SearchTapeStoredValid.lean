import KiwiLean.R412.SearchTapeClockHistory
import KiwiLean.R412.SearchTapeFoldInvariant

/-! No caller assumption that retained clock cells are reduced or
even nonzero-denominator: each executed insertion goes through pack. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid
variable {X I A:Type} {M t:ℕ}

def TapeStage.Canonical (s:TapeStage X M):Prop:=∀z∈s.costs,CertifiedTape z.2
theorem metricPage_canonical (xs:List X) (f:X→X→Fraction×ℕ) :
    ∀z∈(metricPage xs f).1,CertifiedTape z.2 := by
  intro z hz
  change z∈(tabKeys (packMetric f) (xs ×ˢ xs)).1 at hz
  rw [tabKeys,gather_rows,List.mem_map] at hz
  obtain ⟨p,_,rfl⟩:=hz
  exact certified_pack _

theorem LiveStep.output_canonical (L:LiveStep X I M t) (hm:0<M) (p:TapeStage X M) (h:ℕ)
    (s:TapeStage X M) (live:(L.execute hm p h).1=some (some s)):s.Canonical := by
  unfold LiveStep.execute at live;dsimp only at live;split at live
  · split at live
    · contradiction
    rename_i xs H
    change (L.complete hm p h xs).1=some (some s) at live
    unfold LiveStep.complete at live;dsimp only at live;split at live
    · rcases Option.map_eq_some_iff.mp live with ⟨r,_,v⟩
      have u:=Option.some.inj v;subst s
      intro z hz
      exact metricPage_canonical L.xs _ z hz
    simp at live
  simp at live

theorem clockHistory_canonical (hm:0<M) (x:X) (make:TapeStage X M→ℕ→A→LiveStep X I M t) (n:ℕ)
    (u:Fin n→A) (s:TapeStage X M) (R:(clockHistory hm x make n u).1=some (some s)) : s.Canonical :=
  forwardCells_invariant (fun p h a=>(make p h a).execute hm p h) (TapeStage.init x) (fun _ z=>z.Canonical)
    (fun _z hz=>False.elim (List.not_mem_nil hz)) (fun k p _ a z e=>(make p k a).output_canonical hm p k z e) n u s R

theorem TapeStage.Canonical.read {s:TapeStage X M} (H:s.Canonical) (eq:X→X→Bool×ℕ) (u v:X) :
    CertifiedTape (pageRead eq s.costs u v).1:=
  property_of_fetch (bothKeys eq eq) zeroTape CertifiedTape (u,v) s.costs (show CertifiedTape (bitsOf 0) from certified_bits 0) H

#print axioms clockHistory_canonical
#print axioms TapeStage.Canonical.read
end KiwiLean.R412.BitWork
