import KiwiLean.R404.RingRoughInteriorPrice
import KiwiLean.R404.RingPhysicalCollars
import KiwiLean.R404.RingRoundTileChart

/-! The retained sites are exactly the tile centres inside a compactly
contained open chart disk. On those sites a connected switch can be read
from three ordinary positive path bits, without painting the sample. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead KiwiLean.R404.Triangular.PivotalAngle

theorem deepSites_iff {V : Set Site} (D : Pointed V) {x : Site} (vx : x ∈ V) (d : ℝ) :
    x ∈ D.deepSites d ↔ ‖D.relative (center x)‖ < 1-d := by
  let z := D.relative (center x)
  have bound : ‖z‖ ≤ 1 := D.chart_center_bound vx
  constructor
  · intro inside
    have low : d < dist z (direction z.arg) := inside z.arg
    have polar : (‖z‖:ℂ)*direction z.arg = z := by
      rw [Boundary.formula]
      exact Complex.norm_mul_exp_arg_mul_I z
    have eq : z-direction z.arg = ((‖z‖:ℂ)-1)*direction z.arg := by
      rw [sub_mul,one_mul,polar]
    rw [dist_eq_norm,eq,norm_mul,Boundary.unit,mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr bound)] at low
    change ‖z‖ < 1-d
    linarith only [low]
  intro small t
  change ‖z‖ < 1-d at small
  have cmp := abs_norm_sub_norm_le z (direction t)
  rw [← dist_eq_norm,Boundary.unit] at cmp
  change d < dist z (direction t)
  linarith only [small,(abs_le.mp cmp).1]

theorem round_deep_sites {V : Set Site} (D : Pointed V) {s : ℝ} (thin : 10*s ≤ 1/4)
    (fine : tileConstant*(radius V)^(-holder) ≤ 1/4) :
    roundTiles D.toDiskMap s ⊆ V ∩ D.deepSites (1/4) := by
  intro x hx
  have sm : 10*s < 1 := by linarith only [thin]
  have vx := roundTiles_sub D.toDiskMap sm hx
  have mem := mem_closedBall_zero_iff.mp ((roundTiles_chart D.toDiskMap sm).2
    ⟨center x,mem_union.mpr ⟨x,hx,center_tile _⟩,rfl⟩)
  refine ⟨vx,(D.deepSites_iff vx _).mpr ?_⟩
  rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]
  linarith only [thin,fine,mem]

def compactTriple (V S P Q C : Set Site) : Set Config :=
  {ω | let U := ((openSites ω ∩ V) ∩ S) \ C
       across U P (shore C) ∧ across U Q (shore C) ∧ ¬ across U P Q}

theorem compact_switch_on_good {V : Set Site} (D : Pointed V) (dom : Domain V)
    {z : Triple} {d w : ℝ} {ω : Config} (read : D.interiorRead z d w ω)
    (dw : 8*d ≤ w) (small : w ≤ 1/16)
    {S P Q C : Set Site} (core : D.deepSites d ⊆ S)
    (pl : D.arcTube 0 (z 0) w ⊆ P) (pu : P ⊆ D.arcTube 0 (z 0) (2*w))
    (ql : D.arcTube (z 1) (z 2) w ⊆ Q) (qu : Q ⊆ D.arcTube (z 1) (z 2) (2*w))
    (fit : C ⊆ V ∩ D.deepSites (1/4)) (conn : ∀ x ∈ C, ∀ y ∈ C, Walk C x y) :
    ω ∈ switchEvent (D.quad dom z) C ↔ ω ∈ compactTriple V S P Q C := by
  let U := ((openSites ω ∩ V) ∩ S) \ C
  have inside : C ⊆ V ∩ S := by
    intro x hx
    refine ⟨(fit hx).1,core ?_⟩
    intro t
    exact lt_trans (by linarith only [dw,small] : d < 1/4) ((fit hx).2 t)
  have off : Disjoint C (P ∪ Q) := by
    apply disjoint_left.mpr
    intro x hx bank
    have avoid {a b : ℝ} (mem : x ∈ D.arcTube a b (2*w)) : False := by
      obtain ⟨t,_,close⟩ := mem
      linarith only [(fit hx).2 t,close,small]
    exact bank.elim (fun p => avoid (pu p)) (fun q => avoid (qu q))
  have one (c : Bool) : paint C c ω ∈ (D.quad dom z).event ↔
      across ((openSites (paint C c ω) ∩ V) ∩ S) P Q := by
    change across (openSites (paint C c ω) ∩ V) (D.quad dom z).source (D.quad dom z).target ↔ _
    rw [(D.quad_banks dom z).1,(D.quad_banks dom z).2]
    refine read _ ?_ S P Q core pl pu ql qu
    intro x _ t low
    have miss : x ∉ C := fun hit => low.not_gt ((fit hit).2 t)
    simp only [openSites,paint,mem_ofPred_eq,ite_eq_right miss]
  have white : (openSites (paint C true ω) ∩ V) ∩ S = U ∪ C := by
    ext x
    by_cases hit : x ∈ C
    · simp [openSites,paint,hit,(inside hit).1,(inside hit).2]
    simp [U,openSites,paint,hit]
  have black : (openSites (paint C false ω) ∩ V) ∩ S = U := by
    ext x
    by_cases hit : x ∈ C <;> simp [U,openSites,paint,hit]
  change (paint C true ω ∈ (D.quad dom z).event ∧ paint C false ω ∉ (D.quad dom z).event) ↔ _
  rw [one true,one false,white,black]
  exact wired_switch conn off

#print axioms deepSites_iff
#print axioms compact_switch_on_good
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
