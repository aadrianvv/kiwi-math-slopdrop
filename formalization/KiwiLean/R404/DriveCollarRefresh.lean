import KiwiLean.R404.DriveArcRestart

/-! Replacing all colors in the random retained region by an independent
sample preserves the complete lattice law, including every simultaneous
observation outside the original exploration domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

def renew (V W : Set Site) (x : Config × Config) := refresh (region V W x.1) x.1 x.2

theorem renew_preserves (fin : V.Finite) (W : Set Site) :
    MeasurePreserving (renew V W) ((crit).prod crit) crit := by
  let I := {B : Set Site // B ∈ 𝒫 V}
  let _ : Finite I := fin.powerset.to_subtype
  let E := fun B : I => {ω : Config | region V W ω = B.val}
  let r := fun B : I => fun x : Config × Config => refresh B.val x.1 x.2
  have me (B : I) : MeasurableSet (E B) := by
    let h := fun ω => decide (region V W ω = B.val)
    have m : Measurable h := finite_local_measurable fin (fun ω ν he => by
      simp only [h,region_local (W:=W) ω ν he])
    rw [show E B = h ⁻¹' {true} by ext;simp [E,h]]
    exact (measurableSet_singleton true).preimage m
  have eq (S : Set Config) : renew V W ⁻¹' S = ⋃ B : I, r B ⁻¹' (E B ∩ S) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff]
    have same (B : I) : r B x ∈ E B ↔ region V W x.1 = B.val :=
      region_fresh V W B.val (r B x) x.1 fun _ h => refresh_out h _ _
    simp_rw [same]
    constructor
    · exact fun h => ⟨⟨_,inside V W x.1⟩,rfl,h⟩
    rintro ⟨B,h,p⟩
    unfold renew
    rw [h]
    exact p
  have ms {S : Set Config} (m : MeasurableSet S) (B : I) :
      MeasurableSet (r B ⁻¹' (E B ∩ S)) :=
    ((me B).inter m).preimage (refresh_preserves B.val).measurable
  have mr : Measurable (renew V W) := fun S m => (eq S).symm ▸ MeasurableSet.iUnion (ms m)
  refine ⟨mr,?_⟩
  ext S m
  have left : Pairwise (Function.onFun Disjoint (fun B => r B ⁻¹' (E B ∩ S))) := by
    intro B C ne
    apply disjoint_left.mpr
    intro x h g
    have old (B : I) (h : x ∈ r B ⁻¹' (E B ∩ S)) : region V W x.1 = B.val :=
      (region_fresh V W B.val (r B x) x.1 (fun _ z => refresh_out z _ _)).mp h.1
    exact ne (Subtype.ext ((old B h).symm.trans (old C g)))
  have right : Pairwise (Function.onFun Disjoint (fun B => E B ∩ S)) := by
    intro B C ne
    exact disjoint_left.mpr fun _ h g => ne (Subtype.ext (Eq.trans (Eq.symm h.1) g.1))
  have union : (⋃ B : I, E B ∩ S) = S := by
    ext ω
    rw [mem_iUnion]
    exact ⟨by rintro ⟨_,_,p⟩;exact p,fun h => ⟨⟨_,inside V W ω⟩,rfl,h⟩⟩
  rw [Measure.map_apply mr m,eq,measure_iUnion left (ms m)]
  refine Eq.trans ?_ ((measure_iUnion (μ:=crit) right (fun B => (me B).inter m)).symm.trans
    (congrArg (crit) union))
  exact tsum_congr fun B => (refresh_preserves B.val).measure_preimage ((me B).inter m).nullMeasurableSet

#print axioms renew_preserves

end Shadow

end
end KiwiLean.R404.Triangular.Drive
