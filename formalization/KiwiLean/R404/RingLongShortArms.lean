import KiwiLean.R404.RingSpanningGeometry
/-! Two disjoint short arms and one possibly intersecting long arm of the
SAME color imply disjoint witnesses of the two different lengths. The long
endpoint is preserved, and all starts remain in the original source set.
Neither independence nor any order of the three contacts is required. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular
theorem reroute_long_and_short {U W A S:Set Site} {i j k v a b:Site}
  (d:Disjoint U W)(us:U⊆S)(ws:W⊆S)
  (iA:i∈A)(jA:j∈A)(kA:k∈A)(p:Walk U i a)(q:Walk W j b)(long:Walk S k v):
    ∃ L K:Set Site,Disjoint L K ∧ L⊆S ∧ K⊆S ∧ (∃x∈A,Walk L x v) ∧
      ((Walk K i a) ∨ (Walk K j b)):=by
 classical
 let P:=rimPiece U i
 let Q:=rimPiece W j
 have ps:P⊆S:=(rimPiece_sub U i).trans us
 have qs:Q⊆S:=(rimPiece_sub W j).trans ws
 have pq:Disjoint P Q:=d.mono (rimPiece_sub U i) (rimPiece_sub W j)
 have pc {y:Site}(mem:y∈P):Walk P i y:=rimPiece_connected U i i (Walk.refl p.1) y mem
 have qc {y:Site}(mem:y∈Q):Walk Q j y:=rimPiece_connected W j j (Walk.refl q.1) y mem
 have pAvoid:P⊆S\Q:=fun y h=>⟨ps h,fun no=>disjoint_left.mp pq h no⟩
 have qAvoid:Q⊆S\P:=fun y h=>⟨qs h,fun no=>disjoint_left.mp pq no h⟩
 let can(y:Site):Prop:=(∃x∈A,Walk (S\Q) x y) ∨ ∃x∈A,Walk (S\P) x y
 have either:can v:=by
   induction long.2 with
   | refl =>
     by_cases h:k∈Q
     · exact Or.inr ⟨j,jA,(qc h).mono qAvoid⟩
     · exact Or.inl ⟨k,kA,Walk.refl ⟨long.1,h⟩⟩
   | @tail y z prev edge ih =>
     by_cases h:z∈P
     · exact Or.inl ⟨i,iA,(pc h).mono pAvoid⟩
     by_cases g:z∈Q
     · exact Or.inr ⟨j,jA,(qc g).mono qAvoid⟩
     rcases ih ⟨long.1,prev⟩ with ⟨w,wa,walk⟩|⟨w,wa,walk⟩
     · exact Or.inl ⟨w,wa,walk.tail edge.1 ⟨edge.2,g⟩⟩
     · exact Or.inr ⟨w,wa,walk.tail edge.1 ⟨edge.2,h⟩⟩
 rcases either with h|h
 · exact ⟨S\Q,Q,disjoint_left.mpr (fun _ x y=>x.2 y),sdiff_subset,qs,h,Or.inr (qc q)⟩
 exact ⟨S\P,P,disjoint_left.mpr (fun _ x y=>x.2 y),sdiff_subset,ps,h,Or.inl (pc p)⟩
#print axioms reroute_long_and_short
end KiwiLean.R398.Arm.Transform.Stop.Peel
