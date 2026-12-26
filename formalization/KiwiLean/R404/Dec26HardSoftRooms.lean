import KiwiLean.R404.Dec26WholeExteriorBlocksWire
import KiwiLean.R404.Dec26ExteriorCollarRoad
/-! Remove both holes from the *ordinary* crossings supplied to the
signed atlas. A chart whose diameter fits the gap between two wired
widths is either disjoint from both softer cores, or its entire original
on-board portion is already in one harder core. In the latter chart the
hard contour can use only the deterministic exterior. The chart
selection is deterministic, independent of the percolation field. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def clearRoom (V D P Q:Rect)(k:ℕ):Prop :=
  Disjoint V.sites (core D P k ∪ core D Q k)

def panelSites (V D P Q:Rect)(k:ℕ)(ω:Config):Set Site :=
  if clearRoom V D P Q k then V.sites∩(D.sitesᶜ∪openSites ω)
  else V.sites\D.sites

theorem room_diameter (V:Rect)(H:ℕ)(dx:V.xhi-V.xlo≤(H:ℤ))(dy:V.yhi-V.ylo≤(H:ℤ))
    {u v:Site}(up:u∈V.sites)(vp:v∈V.sites):latticeDist u v≤H:=by
  change max (v.1-u.1).natAbs (v.2-u.2).natAbs≤H
  obtain ⟨_,_,_,_⟩:=up
  obtain ⟨_,_,_,_⟩:=vp
  omega

theorem hard_into_ordinary_room (V D P Q:Rect)(k H:ℕ)(ω:Config)
    (dx:V.xhi-V.xlo≤(H:ℤ))(dy:V.yhi-V.ylo≤(H:ℤ)):
    V.sites∩fullWhite D P Q (k+H) ω ⊆ panelSites V D P Q k ω:=by
  rintro u ⟨uv,hard⟩
  by_cases free:clearRoom V D P Q k
  · rw [panelSites,ite_eq_left free]
    exact ⟨uv,hard.elim Or.inl (fun w=>Or.inr w.1)⟩
  rw [panelSites,ite_eq_right free]
  refine ⟨uv,?_⟩
  intro ud
  rcases hard with out|allowed
  · exact out ud
  apply free
  apply disjoint_left.mpr
  intro v vv soft
  have Huv:=room_diameter V H dx dy uv vv
  rcases soft with p|q
  · exact allowed.2 (Or.inl ⟨grow_from_neighbor P Huv p.1,ud⟩)
  exact allowed.2 (Or.inr ⟨grow_from_neighbor Q Huv q.1,ud⟩)

theorem ordinary_room_into_soft (V D P Q:Rect)(k:ℕ)(ω:Config):
    panelSites V D P Q k ω ⊆ V.sites∩fullWhite D P Q k ω:=by
  by_cases free:clearRoom V D P Q k
  · rw [panelSites,ite_eq_left free]
    rintro u ⟨uv,out|w⟩
    · exact ⟨uv,Or.inl out⟩
    exact ⟨uv,Or.inr ⟨w,disjoint_left.mp free uv⟩⟩
  rw [panelSites,ite_eq_right free]
  exact fun _ u=>⟨u.1,Or.inl u.2⟩

/-- All random prices are positive ordinary monochromatic roads in
the one rectangle V∩D. A blocked chart is 100% deterministic. -/
theorem ordinary_price_of_clear (V D P Q:Rect)(k:ℕ)(ω:Config)(A B:Set Site)
    (size:V.smallFor D)(free:clearRoom V D P Q k):
    let W:=V.sites∩D.sites∩openSites ω
    across (panelSites V D P Q k ω) A B ↔
      across W A B ∨
      (((A∩(V.sites\D.sites)).Nonempty ∨ across W A (exposed V D)) ∧
       ((B∩(V.sites\D.sites)).Nonempty ∨ across W B (exposed V D))):=by
  dsimp only
  rw [panelSites,ite_eq_left free]
  have e:V.sites∩(D.sitesᶜ∪openSites ω)=
      (V.sites∩D.sites∩openSites ω)∪(V.sites\D.sites):=by
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_union,mem_compl_iff]
    tauto
  rw [e]
  exact exterior_road V D size _ A B inter_subset_left

#print axioms hard_into_ordinary_room
#print axioms ordinary_room_into_soft
#print axioms ordinary_price_of_clear
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

