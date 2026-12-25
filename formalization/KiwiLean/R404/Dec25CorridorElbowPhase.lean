import KiwiLean.R404.Dec25CorridorCommonCutPhase
import KiwiLean.R404.Dec25CorridorElbowRails

/-! A SINGLE constant transverse phase avoids all limiting child bounds
and all corner-buffer equalities at every integer level. The normal
coordinate is treated differently: its displacement tends to zero
but is never equal to any fixed child bound for all large levels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

def realAxis(b:Bool)(z:ℝ×ℝ):ℝ:=if b then z.2 else z.1

theorem phase_for_children {I:Bool→Type*}[∀b,Fintype (I b)]
    (v:∀b:Bool,I b→ℝ)(L M:Bool→ℝ×ℝ)(z:Bool→ℝ)(q:Quadrant)
    (a b:ℝ)(ab:a<b):
    ∃p∈Ioo a b,∀ᶠ m:ℕ in atTop,
      let s:=1/(m:ℝ)^9
      let w:=s+1/(m:ℝ)
      let V:=fun b=>latchSlope (z b) (if b then q.2 else q.1) m
      (∀(side child b:Bool)(j:ℕ),let t:=if b=side then V b else p+(j:ℝ)*s
        realAxis b (L child)≠t ∧ t≠realAxis b (M child)) ∧
      (∀(side:Bool)(j:ℕ)(u:ℝ),u=V (!side) ∨ (∃i,u=v (!side) i) →
        let y:=p+(j:ℝ)*s; u≠y-w ∧ y+w≠u):=by
  let value:=fun (m:ℕ)(k:(Sigma I) ⊕ (Bool ⊕ (Bool×Bool×Bool)))=>
    match k with
    | .inl x=>v x.1 x.2
    | .inr (.inl e)=>latchSlope (z e) (if e then q.2 else q.1) m
    | .inr (.inr (e,d,f))=>realAxis e (if f then M d else L d)
  let s:=fun m:ℕ=>1/(m:ℝ)^9
  let w:=fun m:ℕ=>s m+1/(m:ℝ)
  obtain ⟨p,hp,all⟩:=single_cut_phase value s w ab
  have off(e:Bool):∀ᶠ m:ℕ in atTop,∀k:Bool×Bool,
      latchSlope (z e) (if e then q.2 else q.1) m≠realAxis e (if k.2 then M k.1 else L k.1):=
    displaced_not_level _ _ _
  refine ⟨p,hp,?_⟩
  filter_upwards [Filter.eventually_all.mpr off] with m normal
  constructor
  · intro side d e j
    by_cases h:e=side
    · simp only [h,ite_true]
      exact ⟨(normal side (d,false)).symm,normal side (d,true)⟩
    simp only [h,ite_false]
    exact ⟨(all m j (.inr (.inr (e,d,false)))).1,(all m j (.inr (.inr (e,d,true)))).1.symm⟩
  intro side j u hu
  rcases hu with rfl|⟨i,rfl⟩
  · exact (all m j (.inr (.inl (!side)))).2
  exact (all m j (.inl ⟨!side,i⟩)).2

#print axioms phase_for_children
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

