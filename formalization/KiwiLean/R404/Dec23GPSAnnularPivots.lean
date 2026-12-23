import KiwiLean.R404.Dec23GPSWildcardAnnulus
import KiwiLean.R404.Dec23GPSSecondPivot
import KiwiLean.R404.Dec23GPSUnstablePivot

/-! The three-site-zone exposure of the actual GPS annular recurrence:
a marked site inside the middle annulus is pivotal for centered arms in
an admissible coloring, producing three disjoint wildcard-arm tests and its
own independent activation. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSCutoff

def permitted (i : Site) (s : ℕ) (w act v : Config) := ∀z,z∉boxAround i s→v z≠w z→act z=true

theorem expose_annulus {s S t T : ℕ} (st : s≤S) (op : 1≤T) (ot : T≤t) {u a : Config}
    (dev : wildcard 0 s t u a) (bad : ¬wildcard 0 S T u (fun _=>false)) :
    ∃j∈band 0 S T,a j=true ∧ ∃v w : Config, v j≠w j ∧ (∀z,z≠j→v z=w z) ∧
      permitted 0 s u a v ∧ permitted 0 s u a w ∧ physicalArms 0 t v ∧ ¬physicalArms 0 t w := by
  obtain ⟨new,gate,yes⟩:=dev
  let set := ((finite_boxAround 0 T).subset (show band 0 S T⊆boxAround 0 T from sdiff_subset)).toFinset
  let x:=mixture set new u
  have within {z : Site} (h : z∈set) : x z=u z := ite_eq_left h
  have eq {z : Site} : z∈set ↔ z∈band 0 S T := Set.Finite.mem_toFinset _
  have no : ¬physicalArms 0 t x := by
    intro hit
    have H : wildcard 0 S T x (fun _=>false) := ⟨x,fun _ _ diff=> (diff rfl).elim,physical_mono op ot hit⟩
    exact bad ((wildcard_local (fun _ hz=>within (eq.mpr hz)) (fun _ _=>rfl)).mp H)
  have changeAll : mixture set x new=new := by
    funext j;by_cases h : j∈set <;> simp [mixture,x,h]
  obtain ⟨j,hj,jn,v,mix,pivot⟩:=intermediate_flip {z | physicalArms 0 t z} set x new (fun e=>no (e.mpr (changeAll.symm ▸ yes)))
  have pj:=eq.mp hj
  have enabled := gate j (fun h => pj.2 ((show latticeDist 0 j≤s from h).trans st)) (fun h => jn ((within hj).trans h.symm))
  let v' := flipAt j v
  have same {z : Site} (h : z≠j) : v' z=v z := by
    change flipAt j v z=v z
    unfold flipAt Function.update
    split
    · rename_i eq;exact (h eq).elim
    · rfl
  have diff : v j≠v' j := by simp [v',flipAt]
  have ok : permitted 0 s u a v := by
    intro z out change
    rcases mix z with h|h
    · by_cases inside : z∈set
      · exact (change (h.trans (within inside))).elim
      · exact gate z out (fun e=>change (h.trans ((ite_eq_right inside).trans e)))
    · exact gate z out (fun e=>change (h.trans e))
  have ok' : permitted 0 s u a v' := by
    intro z h nd
    by_cases key : z=j
    · exact key ▸ enabled
    · exact ok z h (fun e => nd ((same key).trans e))
  change ¬(physicalArms 0 t v ↔ physicalArms 0 t v') at pivot
  refine ⟨j,pj,enabled,?_⟩
  by_cases hit : physicalArms 0 t v
  · exact ⟨v,v',diff,fun _ ne => (same ne).symm,ok,ok',hit,fun other=>pivot ⟨fun _=>other,fun _=>hit⟩⟩
  · have other : physicalArms 0 t v' := by by_contra f;exact pivot (iff_of_false hit f)
    exact ⟨v',v,diff.symm,fun _ ne=>same ne,ok',ok,other,hit⟩

/-- The extra test at j does not require the activation at j; the small
box around j is disjoint from the freely filled center. The other two
tests read only the inner and outer annular zones. -/
theorem exposed_three_tests {s t l h H : ℕ} {j : Site} (hp : 2≤h) (lp : 1≤l) (lt : l≤t) (sw : s≤H)
    (room : boxAround j (h+1)⊆boxAround 0 t \ {0})
    (safe : ∀d:Fin 6,Disjoint (boxAround j (h+1)) ({Clock.neighbor d}∪{z|latticeDist 0 z=t}))
    (away : Disjoint (boxAround j h) (boxAround 0 s))
    {ω a v w : Config} (diff : v j≠w j) (off : ∀z,z≠j→v z=w z)
    (vok : permitted 0 s ω a v) (wok : permitted 0 s ω a w)
    (yes : physicalArms 0 t v) (no : ¬physicalArms 0 t w) :
    wildcard 0 s l ω a ∧ wildcard j 0 h ω a ∧ wildcard 0 H t ω a := by
  refine ⟨⟨v,vok,physical_mono lp lt yes⟩,?_,v,fun z out d=>vok z
    (fun zS => out ((show latticeDist 0 z≤s from zS).trans sw)) d,yes⟩
  have arms : physicalArms j h w := second_pivot hp room safe diff off yes no
  let x (z : Site):=if z∈boxAround j h then w z else ω z
  refine ⟨x,fun z _ d=>?_,(physical_congr (v:=x) (fun z hz => by simp only [x,ite_eq_left hz.1])).mp arms⟩
  by_cases mem : z∈boxAround j h
  · exact wok z (fun hit => disjoint_left.mp away mem hit) (fun e=>d ((ite_eq_left mem).trans e))
  · exact (d (ite_eq_right mem)).elim

#print axioms expose_annulus
#print axioms exposed_three_tests
end KiwiLean.R404.Triangular.GPSLocal
