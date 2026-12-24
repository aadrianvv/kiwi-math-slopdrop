import KiwiLean.R404.Dec24CriticalSixLaw
import KiwiLean.R404.TriangularArmTranslation
/-! It is enough to quote the ordinary critical six-arm estimate at a single
center. Every threshold in the union over lattice sites is uniform by the
exact translation of all six witness walks, not a compactness argument over
centres or an assumption of continuum translation invariance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology

private theorem relative (R:ℝ)(c x:Site):dist (scaledEquilateral R (c+x)) (scaledEquilateral R c) =
    dist (scaledEquilateral R x) (scaledEquilateral R 0) := by
  have h:equilateral 0=0:=norm_eq_zero.mp euclideanRadius_zero
  simp [scaledEquilateral,equilateral_add,h,smul_add,dist_eq_norm]
private theorem shift_to_origin (R u v:ℝ)(c:Site):
    mixedRound R (scaledEquilateral R c) u v ⊆ shiftConfig c ⁻¹' mixedRound R (scaledEquilateral R 0) u v := by
  rintro ω ⟨col,V,a,b,dis,color,arms⟩
  let W:=fun i:Six=> (fun x:Site=>c+x) ⁻¹' V i
  have move (x:Site):dist (scaledEquilateral R (-c+x)) (scaledEquilateral R 0) =
      dist (scaledEquilateral R x) (scaledEquilateral R c):=by
    simpa only [add_neg_cancel_left] using (relative R c (-c+x)).symm
  refine ⟨col,W,a,b,fun i j ne=>Disjoint.preimage _ (dis ne),fun i x hx=>color i (c+x) hx,?_⟩
  intro i
  obtain ⟨a,x,y,b,am,bm,sm,la,e,f,path⟩:=arms i
  refine ⟨-c+a,-c+x,-c+y,-c+b,?_,?_,(move a).le.trans sm,la.trans (move b).ge,
    (adjacent_add_left_iff _ _ _).mpr e,(adjacent_add_left_iff _ _ _).mpr f,?_⟩
  · change c+(-c+a)∈V i;simpa only [add_neg_cancel_left] using am
  · change c+(-c+b)∈V i;simpa only [add_neg_cancel_left] using bm
  apply path.add_left
  intro z hz
  change c+(-c+z)∈V i ∧ u<dist (scaledEquilateral R (-c+z)) (scaledEquilateral R 0) ∧ dist (scaledEquilateral R (-c+z)) (scaledEquilateral R 0)<v
  rw [add_neg_cancel_left,move]
  exact hz

theorem critical_six_of_origin {C β:ℝ} (one:∀u v:ℝ,0<u→u<v→∀ᶠ R:ℝ in atTop,
    (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) u v) ≤ C*(u/v)^(2+β)) :
    CriticalSix C β := by
  intro u v up vp
  filter_upwards [one u v up vp] with R ok c
  apply le_trans _ ok
  have H:=measurePreserving_shiftConfig KiwiLean.R398.Arm.critical c
  have raw:=Measure.le_map_apply (μ:=siteLaw KiwiLean.R398.Arm.critical) H.measurable.aemeasurable (mixedRound R (scaledEquilateral R 0) u v)
  rw [H.map_eq] at raw
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (measure_mono (shift_to_origin R u v c)).trans raw
#print axioms critical_six_of_origin
end KiwiLean.R404.Triangular.OrdinaryArms
