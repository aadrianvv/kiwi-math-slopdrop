import KiwiLean.R404.PivotalPin
import KiwiLean.R404.PivotalUniform

/-! # Uniform lower price on one bounded radius window

No bound on the number of sites or physical diameter of the domain
is used. The pinned pattern has a finite cost depending only on the
upper bound on the radius and the minimum angular gap. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real MeasureTheory ProbabilityTheory
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical ENNReal

theorem finite_pool (R : ℝ) : (pool R).Finite := by
  apply (finite_euclideanDisk (R+1)).subset
  intro i hi
  change euclideanRadius i < _
  rw [← center_norm]
  exact (show ‖center i‖ ≤ R from hi).trans_lt (by linarith)

theorem pin_price (R : ℝ) (T U : Set Site) :
    (siteLaw critical).real (pin R T U) = (1/2:ℝ)^(finite_pool (R+1)).toFinset.card := by
  let F := (finite_pool (R+1)).toFinset
  let f := fun i : Site => decide (i = 0 ∨ i ∈ T ∪ U)
  have eq : pin R T U = (F : Set Site).pi (fun i => {f i}) := by
    ext ω
    simp only [pin,F,Set.mem_pi,Finset.mem_coe,Set.Finite.mem_toFinset,mem_singleton_iff,mem_ofPred_eq]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    conv_rhs => rw [Bool.eq_iff_iff]
    simp [f]
  rw [eq,measureReal_def,siteLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro i _
  change (bernoulliMeasure true false critical).real {f i} = (1:ℝ)/2
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases f i <;> norm_num [critical,unitInterval.symm]

def pinCost (M h : ℝ) := (1/2:ℝ)^(finite_pool (2*accessBound M h+1+1)).toFinset.card

theorem pinCost_pos (M h : ℝ) : 0 < pinCost M h := by unfold pinCost;positivity

theorem price_window {Q : Quad} (marked : MarkedQuad Q) {h M : ℝ}
    (top : radius Q.sites ≤ M) (large : 2 ≤ legRatio * radius Q.sites)
    (hp : 0 < h) (hs : h ≤ legRatio/16)
    (mesh : tileConstant * radius Q.sites ^ (-holder) ≤ h/16)
    (wide : Wide (32*h)⁻¹ Q.offsets) : pinCost M h ≤ price Q := by
  obtain ⟨V,dom,D,z,_,tag,rfl⟩ := marked
  change Wide (32*h)⁻¹ z at wide
  have ready : ScaleRoom D h M :=
    ⟨top,large,hp,hs,fun i hi a ha b hb => (D.toDiskMap.power_mesh i hi a ha b hb).trans mesh⟩
  have g := wide.tip 0
  have l := wide.tip 2
  have m := wide.first
  have n := wide.last
  simp only [one_div,inv_inv,distEnd,le_min_iff] at g l m n
  obtain ⟨T,U,a,c,off⟩ := ready.pair
    (show Room h 0 (z 0) from ⟨le_rfl,(tag.range _).2.le,by rw [sub_zero];exact g.1⟩)
    (show Room h (z 1) (z 2) from ⟨(tag.range _).1.le,(tag.range _).2.le,n.1⟩) tag.first.le
  obtain ⟨_,_,b,e,_⟩ := ready.pair
    (show Room h (z 0) (z 1) from ⟨(tag.range _).1.le,(tag.range _).2.le,m.1⟩)
    (show Room h (z 2) (2*π) from ⟨(tag.range _).1.le,le_rfl,l.2⟩) tag.next.le
  have p := accessBound_pos (h := h) (D.toDiskMap.pos.trans_le ready.top)
  have sub := pin_pivot dom tag a c off b e (by positivity)
  rw [pinCost,← pin_price _ T U]
  exact measureReal_mono sub

#print axioms price_window
end KiwiLean.R404.Triangular.PivotalAngle
