import KiwiLean.R412.SearchForestStockPage
/-! Genuine work and storage bounds for all seam/owner records of a shape.
In particular, both seam arrays are built and their full Cartesian square
is materialized before the owner/seam grid is copied to the output. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {X:Type} {h:ℕ}
def ownerCap (h n:ℕ) := (n+2)^(4*h)
def seamCap (h n:ℕ) := (n+2)^(3*h)
def pageLen (h n:ℕ) := ownerCap h n*(seamCap h n*seamCap h n)
def pageCost (h n:ℕ) :=
  let p:=ownerCap h n;let v:=seamCap h n
  wordVisit n (4*h)+wordVisit n (3*h)+(5*p+1)+crossCost v v+crossCost p (v*v)+(4*pageLen h n+1)+8
theorem written_caps {N:Type} (xs:List X) (ks:List N) (l:ℕ) (hk:ks.length≤l) :
    (writtenWords xs ks).1.length≤(xs.length+2)^l ∧ (writtenWords xs ks).2≤wordVisit xs.length l := by
  refine ⟨?_,(writtenWords_work ..).le.trans (wordVisit_mono xs.length hk)⟩
  rw [writtenWords_length];exact (Nat.pow_le_pow_left (Nat.le_add_right xs.length 2) _).trans (Nat.pow_le_pow_right (by omega) hk)
theorem surveyPage_bounds (b:Shape h) (i:ℕ) (xs:List X) :
    (surveyPage b i xs).2≤pageCost h xs.length ∧ (surveyPage b i xs).1.length≤pageLen h xs.length := by
  let S:=Executable.stock h;let n:=xs.length;let P:=writtenWords xs (S.nodes b);let V:=writtenWords xs (S.seams b)
  let a:=stampRecords 0 P.1;let u:=crossRecords V.1 V.1;let t:=crossRecords a.1 u.1
  let z:=mapRecords (surveyEntry b i) t.1;let p:=ownerCap h n;let v:=seamCap h n
  have Pcap:=written_caps xs (S.nodes b) (4*h) ((S.pins_len b).le.trans b.sizes.1)
  have Vcap:=written_caps xs (S.seams b) (3*h) ((S.cuts_len b).le.trans b.sizes.2)
  change P.1.length≤p ∧ P.2≤wordVisit n (4*h) at Pcap
  change V.1.length≤v ∧ V.2≤wordVisit n (3*h) at Vcap
  have va:a.1.length≤p := by change (stampRecords 0 P.1).1.length≤_;rw [stampRecords_val,List.length_zipIdx];exact Pcap.1
  have vu:u.1.length≤v*v := by change (crossRecords V.1 V.1).1.length≤_;rw [crossRecords_val,List.length_product];exact Nat.mul_le_mul Vcap.1 Vcap.1
  have vt:t.1.length≤pageLen h n := by change (crossRecords a.1 u.1).1.length≤_;rw [crossRecords_val,List.length_product];exact Nat.mul_le_mul va vu
  have vz:z.1.length≤pageLen h n := by change (mapRecords _ t.1).1.length≤_;rw [mapRecords_val,List.length_map];exact vt
  have ca:a.2≤5*p+1:=(stampRecords_cost ..).le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 Pcap.1) 1)
  have cu:u.2≤crossCost v v:=(crossRecords_cost ..).trans (crossCost_mono Vcap.1 Vcap.1)
  have ct:t.2≤crossCost p (v*v):=(crossRecords_cost ..).trans (crossCost_mono va vu)
  have cz:z.2≤4*pageLen h n+1:=(mapRecords_cost ..).le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 vt) 1)
  refine ⟨?_,vz⟩;change P.2+V.2+a.2+u.2+t.2+z.2+8≤_
  change _≤wordVisit n (4*h)+wordVisit n (3*h)+(5*p+1)+crossCost v v+crossCost p (v*v)+(4*pageLen h n+1)+8
  omega

theorem cross_growth {B:Type} {s a b:B→ℕ} (u:VisitGrowth s a) (v:VisitGrowth s b) :
    VisitGrowth s (fun i=>crossCost (a i) (b i)) :=
  (VisitGrowth.const 1).add (u.mul (((((VisitGrowth.const 4).mul v).add (VisitGrowth.const 1)).add ((VisitGrowth.const 2).mul v)).add (VisitGrowth.const 4)))
theorem survey_growth (h:ℕ) : VisitGrowth id (pageLen h) ∧ VisitGrowth id (pageCost h) := by
  have z:=(VisitGrowth.self (id:ℕ→ℕ)).add (VisitGrowth.const 2)
  have p:VisitGrowth id (ownerCap h):=z.pow (4*h)
  have v:VisitGrowth id (seamCap h):=z.pow (3*h)
  have L:VisitGrowth id (pageLen h):=p.mul (v.mul v)
  have A:=(wordVisit_growth (4*h)).add (wordVisit_growth (3*h))
  have C:=(A.add (((VisitGrowth.const 5).mul p).add (VisitGrowth.const 1))).add (cross_growth v v)
  exact ⟨L,(((C.add (cross_growth p (v.mul v))).add (((VisitGrowth.const 4).mul L).add (VisitGrowth.const 1))).add (VisitGrowth.const 8))⟩
#print axioms surveyPage_bounds
#print axioms survey_growth
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

