import KiwiLean.R404.RingRoughForkCrop

/-! Reading a marked port from an interior neighbourhood, even after
arbitrary deep repainting. The four endpoint exceptions refer only to
arms of the original sample. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead

theorem tube_apart {V : Set Site} (D : Pointed V) {a A c C g w : ℝ} (gp : 0 < g)
    (mid : g ≤ c-A) (ends : g ≤ 2*π+a-C) {x y : Site}
    (left : x ∈ D.arcTube a A w) (right : y ∈ D.arcTube c C w) :
    g/8-2*w ≤ dist (D.relative (center x)) (D.relative (center y)) := by
  obtain ⟨s,hs,sx⟩ := left
  obtain ⟨t,ht,ty⟩ := right
  have far := separated_lifts gp mid ends hs ht
  unfold tipDist at sx ty
  rw [dist_comm] at sx
  linarith only [far,sx,ty,dist_triangle (direction s) (D.relative (center x)) (D.relative (center y)),
    dist_triangle (direction s) (D.relative (center y)) (direction t)]

theorem tile_in_tube {V : Set Site} (D : Pointed V) {a A w : ℝ}
    (mesh : tileConstant*(radius V)^(-holder) ≤ w) :
    D.arcTiles a A ⊆ D.arcTube a A w := by
  rintro x ⟨vx,t,ht,hit⟩
  refine ⟨t,ht,?_⟩
  rw [tipDist,← D.relative_edge t,D.relative_dist]
  exact (D.toDiskMap.power_mesh x vx _ (center_tile _) _ hit).trans mesh

theorem painted_rim_prefix {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {t out : ℝ} (room : out+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    {x y : Site} (near : D.tipDist t x ≤ out) (far : out < D.tipDist t y)
    (path : Walk (W ∩ V) x y) :
    ∃ z, out ≤ D.tipDist t z ∧ Walk (openSites ω ∩ V) x z := by
  rcases path.stay_or_first_exit (D:={i | D.tipDist t i ≤ out}) near with
    stay | ⟨i,j,track,step,uj,off⟩
  · exact (far.not_ge (Walk.target_mem stay).2).elim
  have pay := (abs_le.mp (D.tipDist_mesh t i (Walk.target_mem track).1.2 j uj.2 step)).2
  unfold localError at pay
  have low : D.tipDist t i ≤ out := (Walk.target_mem track).2
  have cap : D.tipDist t j ≤ 1/4 := by linarith only [pay,low,room]
  have bd : out ≤ 1/4 := by
    have e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos (-holder))
    linarith only [e,room]
  refine ⟨j,(lt_of_not_ge off).le,?_⟩
  have pre : Walk (openSites ω ∩ V) x i := track.mono (V:=openSites ω ∩ V) (fun z hz =>
    ⟨(same z hz.1.2 t (hz.2.trans bd)).mp hz.1.1,hz.1.2⟩)
  exact pre.tail step ⟨(same j uj.2 t cap).mp uj.1,uj.2⟩

theorem anchor_tube_end {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {a A w cut out : ℝ} (lo : 0 ≤ a) (hi : A ≤ 2*π)
    (cp : 0 < cut) (co : cut ≤ out) (wc : w ≤ cut/2)
    (mesh : 16*(tileConstant*(radius V)^(-holder)) ≤ cut)
    (room : out+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    (attach : D.localAttachment w (cut/8) ω)
    (good : ∀ t ∈ ({a,A} : Set ℝ), ω ∉ arm V (D.tipDist t) cut out)
    {x y : Site} (left : x ∈ D.arcTube a A w)
    (gap : 3*out < dist (D.relative (center x)) (D.relative (center y)))
    (path : Walk (W ∩ V) x y) :
    ∃ z ∈ D.openArcBank a A, Walk (W ∩ V) x z := by
  obtain ⟨t,ht,near⟩ := left
  have far (s : ℝ) (low : D.tipDist s x ≤ cut) : out < D.tipDist s y := by
    have tri := dist_triangle (D.relative (center x)) (direction s) (D.relative (center y))
    rw [dist_comm (direction s)] at tri
    unfold tipDist at low ⊢
    linarith only [gap,co,cp,tri,low]
  have margin (s : ℝ) (endpt : s ∈ ({a,A} : Set ℝ)) : cut/2 < |t-s| := by
    by_contra! no
    have low : D.tipDist s x ≤ cut := by
      linarith only [D.shift_tip_bound x s t,near,wc,no]
    obtain ⟨z,hz,p⟩ := D.painted_rim_prefix same room (low.trans co) (far s low) path
    exact good s endpt ⟨x,z,low,hz,p⟩
  have leftGap := margin a (by simp)
  have rightGap := margin A (by simp)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at leftGap
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at rightGap
  have low := near.trans (wc.trans (half_le_self cp.le))
  obtain ⟨z,hz,p⟩ := D.painted_rim_prefix same room (low.trans co) (far t low) path
  obtain ⟨i,j,edge,track⟩ := attach t x z near (by linarith only [hz,cp,co]) p
  have mid := D.exposed_at_buffered_mark D.toDiskMap.power_mesh
    (show cut/2 ≤ t by linarith only [lo,leftGap])
    (show t ≤ 2*π-cut/2 by linarith only [hi,rightGap])
    (show 2*(cut/8+tileConstant*(radius V)^(-holder)) < cut/2 by linarith only [mesh,cp])
    edge.inside edge.outside edge.adj (Walk.target_mem track).2
  obtain ⟨v,ev,ml,mr⟩ := mid
  refine ⟨i,⟨v,ev,by linarith only [ml,leftGap],by linarith only [mr,rightGap]⟩,?_⟩
  have e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos (-holder))
  have small : cut/8 ≤ 1/4 := by linarith only [room,e,co,cp]
  exact track.mono (V:=W ∩ V) (fun u hu => ⟨(same u hu.1.2 t (hu.2.trans small)).mpr hu.1.1,hu.1.2⟩)

#print axioms anchor_tube_end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
