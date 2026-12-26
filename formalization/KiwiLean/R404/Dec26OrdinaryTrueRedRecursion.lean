import KiwiLean.R404.Dec26OrdinaryFreshForest
import KiwiLean.R404.RingWiredExterior

/-! Exact decomposition in one encompassing ambient room, for ALL
overlapping query domains. On a stopped exterior, its red portion in V
is an unpainted set of sites, not a single magically connected vertex.
All remaining original red paths stay in one actual fresh child.
This is a simultaneous topological identity, not a limit assertion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set RimRead KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

theorem reached_internal_red {V W:Set Site}{w:Config}(out:W⊆Vᶜ):
    V∩future V W w⊆openSites w := by
  rintro z ⟨vz,_,_,path⟩
  rcases path.target_mem with ok|seed
  · exact ok.1
  · exact False.elim (out seed vz)

theorem reached_propagates {V W:Set Site}{w:Config}{x y:Site}
    (m:x∈future V W w)(h:Walk (V∩openSites w) x y):y∈future V W w := by
  obtain ⟨s,hs,p⟩:=m
  exact ⟨s,hs,p.trans (h.mono (fun _ z=>Or.inl ⟨z.2,z.1⟩))⟩

theorem red_outside_hidden {V W:Set Site}{w:Config}{z:Site}(mem:z∈V∩openSites w)
    (miss:z∉future V W w):z∈unseen V (future V W w) := by
  refine ⟨mem.1,?_⟩
  rintro y ⟨seed,hs,path⟩ edge
  exact miss ⟨seed,hs,path.tail edge (Or.inl ⟨mem.2,mem.1⟩)⟩

theorem original_path_splits {V W D:Set Site}{w:Config}(out:W⊆Vᶜ)(inside:D⊆V)(x y:Site):
    let F:=future V W w
    Walk (D∩openSites w) x y ↔ Walk (D∩F) x y ∨
      Walk ((D∩pocket V F x)∩openSites w) x y := by
  intro F
  have lift {s t:Site}(h:Walk (D∩openSites w) s t):Walk (V∩openSites w) s t:=
    h.mono (V:=V∩openSites w) (fun _ m=>⟨inside m.1,m.2⟩)
  constructor
  · intro h
    by_cases inF:x∈F
    · exact Or.inl ((h.restrict_of_component (V:=F) (fun _ hz=>reached_propagates inF (lift hz))).mono (V:=D∩F)
        (fun _ m=>⟨m.1.1,m.2⟩))
    · have stay {z:Site}(u:Walk (D∩openSites w) x z):z∈pocket V F x := by
        apply Walk.mono inter_subset_right
        apply u.restrict_of_component
        intro t v
        exact red_outside_hidden (lift v).target_mem (fun mt=>inF (reached_propagates mt (lift v).symm))
      exact Or.inr ((h.restrict_of_component (V:=pocket V F x) (fun _ hz=>stay hz)).mono (V:=(D∩pocket V F x)∩openSites w)
        (fun _ m=>⟨⟨m.1.1,m.2⟩,m.1.2⟩))
  · rintro (h|h)
    · exact h.mono (V:=D∩openSites w) (fun _ m=>⟨m.1,reached_internal_red out ⟨inside m.1,m.2⟩⟩)
    · exact h.mono (V:=D∩openSites w) (fun _ m=>⟨m.1.1,m.2⟩)

def freshChildren (V F:Set Site)(fin:V.Finite):Finset (Set Site):=
  ((fin.subset (fun _ m=>m.1):(unseen V F).Finite).toFinset).image (pocket V F)

theorem children_link {V F:Set Site}{x y:Site}(h:Walk (unseen V F) x y):
    pocket V F x=pocket V F y :=
  Set.ext (fun _ => ⟨fun hz=>h.symm.trans hz,fun hz=>h.trans hz⟩)

theorem contact_in_one_child {V W D:Set Site}{w:Config}(out:W⊆Vᶜ)(fin:V.Finite)(inside:D⊆V)
    (A B:Set Site):
    let F:=future V W w
    across (D∩openSites w) A B ↔ across (D∩F) A B ∨
      ∃C∈freshChildren V F fin, across ((D∩C)∩openSites w) A B := by
  intro F
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    obtain (known|fresh):=(original_path_splits out inside x y).mp path
    · exact Or.inl ⟨x,hx,y,hy,known⟩
    · have u:x∈unseen V F:=(pocket_subset V F x fresh.1.1.2)
      exact Or.inr ⟨pocket V F x,Finset.mem_image.mpr ⟨x,(Set.Finite.mem_toFinset _).mpr u,rfl⟩,
        x,hx,y,hy,fresh⟩
  · rintro (⟨x,hx,y,hy,known⟩|⟨C,_,x,hx,y,hy,path⟩)
    · exact ⟨x,hx,y,hy,(original_path_splits out inside x y).mpr (.inl known)⟩
    · exact ⟨x,hx,y,hy,path.mono (V:=D∩openSites w) (fun _ m=>⟨m.1.1,m.2⟩)⟩

#print axioms original_path_splits
#print axioms contact_in_one_child
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end

