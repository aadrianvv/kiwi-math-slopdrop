import KiwiLean.R404.Dec26OrdinaryFreshForest
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R398.ArmDomain

/-! No independent simple-connectedness assumption about a selected
unexplored chamber is needed. The exterior wire may be ANY subset of
the original exterior. Every reached site in the board has a reached
predecessor; every excluded boundary-layer site can therefore escape.
Other chambers can escape to that layer along their own component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

private theorem reached_not_hidden {V W:Set Site}{w:Config}(out:W⊆Vᶜ):
    Disjoint (future V W w) (unseen V (future V W w)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s,hs,first,steps⟩ h
  change z∈V ∧ ∀y∈future V W w,¬adjacent y z at h
  cases steps with
  | refl => exact out hs h.1
  | @tail a b prev edge =>
    exact h.2 a ⟨s,hs,first,prev⟩ edge.1

theorem chamber_walk {U:Set Site}{a b:Site}(h:Walk U a b):
    Walk {z|Walk U a z} a b :=
  (h.restrict_of_component (V:={z|Walk U a z}) (fun _ hz=>hz)).mono inter_subset_right

private theorem other_component_exits {U:Set Site}(fin:U.Finite){a z:Site}
    (inside:z∈U)(apart:¬Walk U a z) :
    ∃y∉U,Walk {t|¬Walk U a t} z y := by
  let C:Set Site:={y|Walk U z y}
  have fc:C.Finite:=fin.subset (fun _ (w:Walk U z _)=>w.target_mem)
  have hc:z∈C:=Walk.refl inside
  obtain ⟨x,hx,maximal⟩:=Finset.exists_max_image fc.toFinset (fun x:Site=>x.1)
    ⟨z,fc.mem_toFinset.mpr hc⟩
  let y:Site:=(x.1+1,x.2)
  have adj:adjacent x y:=by simp [adjacent,y]
  have px:Walk U z x:=fc.mem_toFinset.mp hx
  have off:y∉U:=by
    intro hy
    have le:=maximal y (fc.mem_toFinset.mpr (px.tail adj hy))
    change x.1+1≤x.1 at le;omega
  have walk:Walk {t|¬Walk U a t} z x:=
    (chamber_walk px).mono (V:={t|¬Walk U a t}) (fun _ (h:Walk U z _) (pr:Walk U a _)=>apart (pr.trans h.symm))
  exact ⟨y,off,walk.tail adj (fun (bad:Walk U a y)=>off bad.target_mem)⟩

private theorem excluded_exits {V W:Set Site}(dom:Domain V){w:Config}(out:W⊆Vᶜ)(a:Site)
    {z:Site}(off:z∉unseen V (future V W w))(r:ℝ):
    ∃y,Walk (pocket V (future V W w) a)ᶜ z y ∧ r<euclideanRadius y := by
  let F:=future V W w
  let P:=pocket V F a
  have ps:P⊆V:=fun _ h=>(pocket_subset V F a h).1
  have outer (b:Site)(hb:b∉V):∃y,Walk Pᶜ b y ∧ r<euclideanRadius y := by
    obtain ⟨y,trace,far⟩:=dom.2.2.2 b hb r
    exact ⟨y,trace.mono (compl_subset_compl.mpr ps),far⟩
  by_cases hv:z∈V
  · have near:∃t∈F,adjacent t z:=by
      by_contra! h
      exact off ⟨hv,h⟩
    obtain ⟨t,mt,adj⟩:=near
    obtain ⟨s,hs,path⟩:=mt
    have raw:Walk F s t:=
      (chamber_walk path).mono (V:=F) (fun b p=>⟨s,hs,p⟩)
    have untouched:F⊆Pᶜ:=fun _ m pr=>
      disjoint_left.mp (reached_not_hidden out) m (pocket_subset V F a pr)
    have backPath:Walk Pᶜ z s:=((raw.mono untouched).tail adj
      (fun hit=>off (pocket_subset V F a hit))).symm
    obtain ⟨y,last,far⟩:=outer s (out hs)
    exact ⟨y,backPath.trans last,far⟩
  · exact outer z hv

theorem pocket_exterior_escapes {V W:Set Site}(dom:Domain V){w:Config}(out:W⊆Vᶜ)(a:Site)
    {z:Site}(off:z∉pocket V (future V W w) a)(r:ℝ):
    ∃y,Walk (pocket V (future V W w) a)ᶜ z y ∧ r<euclideanRadius y := by
  let U:=unseen V (future V W w)
  by_cases mz:z∈U
  · have fin:U.Finite:=dom.1.subset (fun _ h=>h.1)
    obtain ⟨t,mt,path⟩:=other_component_exits fin mz off
    obtain ⟨y,last,far⟩:=excluded_exits dom out a mt r
    exact ⟨y,path.trans last,far⟩
  · exact excluded_exits dom out a mz r

theorem actual_chamber_domain {V W:Set Site}(dom:Domain V){w:Config}(out:W⊆Vᶜ){a:Site}
    (seen:a∈unseen V (future V W w)):
    Domain ((fun z=>a+z) ⁻¹' pocket V (future V W w) a) := by
  let U:=unseen V (future V W w)
  let P:=pocket V (future V W w) a
  let B:=(fun z=>a+z) ⁻¹' P
  have ps:P⊆V:=fun _ h=>(pocket_subset _ _ _ h).1
  have zero:(0:Site)∈B:=by
    change Walk U a (a+0);rw [add_zero];exact Walk.refl seen
  have transback {x y:Site}(path:Walk P x y):Walk B (-a+x) (-a+y) :=
    path.add_left (-a) (by intro u hu;change a+(-a+u)∈P;simpa only [add_neg_cancel_left] using hu)
  refine ⟨(dom.1.subset ps).preimage ((Equiv.addLeft a).injective.injOn),zero,?_,?_⟩
  · intro z hz
    have path:Walk U a (a+z):=hz
    simpa only [neg_add_cancel,neg_add_cancel_left] using transback (chamber_walk path)
  · intro z hz r
    obtain ⟨y,path,far⟩:=pocket_exterior_escapes dom out a hz (r+euclideanRadius a)
    have back:Walk Bᶜ (-a+(a+z)) (-a+y) := path.add_left (-a)
      (by intro c hc;change c∉P at hc;change a+(-a+c)∉P;simpa only [add_neg_cancel_left] using hc)
    have bound:euclideanRadius (a+(-a+y))≤euclideanRadius a + euclideanRadius (-a+y):=by
      simpa only [euclideanRadius,equilateral_add] using norm_add_le (equilateral a) (equilateral (-a+y))
    rw [add_neg_cancel_left] at bound
    exact ⟨_,by simpa only [neg_add_cancel_left] using back,by linarith⟩

#print axioms actual_chamber_domain
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end

