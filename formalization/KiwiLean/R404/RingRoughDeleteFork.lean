import KiwiLean.R404.RingRoughTubeAnchor
import KiwiLean.R404.RingDualFaults

/-! No macroscopic dark crossing is created when all bright fork zones
are simultaneously removed. A dark crossing between the two remaining
closed arcs then reaches the true banks. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead

theorem fork_shadow_short {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {h b L : ℝ} (lp : 0 < L)
    (room : h+L+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    (safe : ω ∉ D.forkEscape h b L) {x y : Site} (base : x ∈ D.forkZone h b ω)
    (path : Walk ((W \ D.forkZone h b ω)ᶜ ∩ V) x y) :
    dist (D.relative (center x)) (D.relative (center y)) < L := by
  let Z := fun i => D.relative (center i)
  let S := (W \ D.forkZone h b ω)ᶜ ∩ V
  let e := tileConstant*(radius V)^(-holder)
  obtain ⟨t,near,_⟩ := base.2
  have ep : 0 < e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)
  have dark (v : Site) (vs : v ∈ S) (close : dist (Z x) (Z v) ≤ L+2*e) :
      v ∈ D.forkShadow h b ω := by
    by_cases hit : v ∈ D.forkZone h b ω
    · exact Or.inr hit
    have low : D.tipDist t v ≤ 1/4 := by
      change h+L+2*e ≤ 1/4 at room
      change dist (Z x) (direction t) ≤ h at near
      change dist (Z v) (direction t) ≤ 1/4
      rw [dist_comm] at close
      linarith only [near,room,close,dist_triangle (Z v) (Z x) (direction t)]
    left
    rw [spin_flip_open]
    exact ⟨fun op => vs.1 ⟨(same v vs.2 t low).mpr op,hit⟩,vs.2⟩
  let K := {v | dist (Z x) (Z v) < L}
  have sub : S ∩ K ⊆ D.forkShadow h b ω := by
    intro v hv
    exact dark v hv.1 (by linarith only [show dist (Z x) (Z v) < L from hv.2,ep])
  rcases path.stay_or_first_exit (D:=K) (show dist (Z x) (Z x) < L by rwa [dist_self]) with
    stay | ⟨i,j,track,step,js,off⟩
  · exact (Walk.target_mem stay).2
  have close : dist (Z x) (Z j) ≤ L+2*e := (dist_triangle _ (Z i) _).trans
    (add_le_add (show dist (Z x) (Z i) < L from (Walk.target_mem track).2).le
      (D.chart_center_step (Walk.target_mem track).1.2 js.2 step))
  exact (safe ⟨x,base,j,(track.mono sub).tail step (dark j js close),le_of_not_gt off⟩).elim

theorem remove_dark_fakes {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {h b L : ℝ} (lp : 0 < L)
    (room : h+L+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    (safe : ω ∉ D.forkEscape h b L) {x y : Site}
    (gap : 2*L ≤ dist (D.relative (center x)) (D.relative (center y)))
    (path : Walk ((W \ D.forkZone h b ω)ᶜ ∩ V) x y) :
    Walk (Wᶜ ∩ V) x y := by
  refine (path.restrict_of_component (V:=Wᶜ ∩ V) ?_).mono inter_subset_right
  intro z p
  refine ⟨?_,(Walk.target_mem p).2⟩
  intro wz
  have base : z ∈ D.forkZone h b ω :=
    of_not_not fun no => (Walk.target_mem p).1 ⟨wz,no⟩
  have one := D.fork_shadow_short same lp room safe base p.symm
  have two := D.fork_shadow_short same lp room safe base (p.symm.trans path)
  rw [dist_comm] at one
  exact (gap.not_gt ((dist_triangle _ (D.relative (center z)) _).trans_lt
    ((add_lt_add one two).trans_eq (two_mul L).symm)))

theorem tube_to_true_banks {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {a A c C g w cut out : ℝ} (gp : 0 < g) (mid : g ≤ c-A) (ends : g ≤ 2*π+a-C)
    (ap : 0 ≤ a) (ct : C ≤ 2*π)
    (cp : 0 < cut) (co : cut ≤ out) (wc : w ≤ cut/2) (space : 3*out < g/8-2*w)
    (mesh : 16*(tileConstant*(radius V)^(-holder)) ≤ cut)
    (room : out+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    (attach : D.localAttachment w (cut/8) ω)
    (good : ω ∉ ⋃ i : Fin 4, arm V (D.tipDist (ends4 a A c C i)) cut out)
    {x y : Site} (left : x ∈ D.arcTube a A w) (right : y ∈ D.arcTube c C w)
    (path : Walk (W ∩ V) x y) :
    across (W ∩ V) (D.openArcBank a A) (D.openArcBank c C) := by
  have gap := space.trans_le (D.tube_apart gp mid ends left right)
  have xA : a ≤ A := by obtain ⟨_,hs,_⟩ := left; exact hs.1.trans hs.2
  have yC : c ≤ C := by obtain ⟨_,hs,_⟩ := right; exact hs.1.trans hs.2
  have ij (i : Fin 4) : ω ∉ arm V (D.tipDist (ends4 a A c C i)) cut out :=
    fun h => good (mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨z,hz,p⟩ := D.anchor_tube_end same ap (by linarith only [gp,mid,yC,ct])
    cp co wc mesh room attach (by
      rintro s (rfl | hs)
      · exact ij 0
      rw [mem_singleton_iff.mp hs]; exact ij 1) left gap path
  rw [dist_comm] at gap
  obtain ⟨v,hv,q⟩ := D.anchor_tube_end same (by linarith only [gp,mid,xA,ap]) ct
    cp co wc mesh room attach (by
      rintro s (rfl | hs)
      · exact ij 2
      rw [mem_singleton_iff.mp hs]; exact ij 3) right gap path.symm
  exact ⟨z,hz,v,hv,(p.symm.trans path).trans q⟩

#print axioms remove_dark_fakes
#print axioms tube_to_true_banks
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
