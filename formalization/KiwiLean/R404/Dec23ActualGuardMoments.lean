import KiwiLean.R404.Dec23CoreWindowUI
import KiwiLean.R404.Dec23CleanRootPair
/-! Genuine L² domination for the retained roots by ordinary ONE-arm counts
at the *coarse* aperture independent of the fine terminal cell scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical BigOperators

theorem measurable_hit_terminal (z:Site)(B:Set Site):
    MeasurableSet {ω:Config|hitsPiece (openSites ω) z B}:=by
  have H:{ω:Config|hitsPiece (openSites ω) z B}=⋃y:B,{ω:Config|Walk (openSites ω) z y.1}:=by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,hitsPiece,sitePiece]
    constructor
    · rintro ⟨y,h,hy⟩;exact ⟨⟨y,hy⟩,h⟩
    · rintro ⟨y,h⟩;exact ⟨y.val,h,y.property⟩
  rw [H]
  exact MeasurableSet.iUnion (fun y=>measurableSet_walk (fun x=>(measurableSet_singleton true).preimage (measurable_pi_apply x)) z y.1)

def spanRootCount (I:Finset Site)(B:Set Site)(ω:Config):ℝ:=
  ∑z∈I,{w:Config|hitsPiece (openSites w) z B}.indicator (fun _=>(1:ℝ)) ω

theorem spanRootCount_eq (I:Finset Site)(B:Set Site)(ω:Config):
    spanRootCount I B ω=((I.filter (fun z=>hitsPiece (openSites ω) z B)).card:ℝ):=by
  change (∑z∈I,if hitsPiece (openSites ω) z B then (1:ℝ) else 0)=_
  rw [←Finset.sum_filter];simp

theorem true_guard_second_moment (p:Set.Icc (0:ℝ) 1)(o:Site){t:ℕ}(tp:0<t){k K:ℝ}(kp:0≤k)(K0:0≤K)
    (arms:∀x:Site,∀L:ℕ,0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (B:Set Site)(separated:∀z∈reservoirCore o t,∀b∈B,3*t≤latticeDist z b):
    let X:=fun ω=>k*spanRootCount (reservoirCore o t) B ω
    Integrable (fun ω=>X ω^2) (siteLaw p) ∧ (∫ω,X ω^2 ∂siteLaw p)≤
      coreSecondConstant K*(k*(t:ℝ)^volumeExponent)^2:=by
  intro X
  let I:=reservoirCore o t
  apply inner_arm_dominated_second p o tp K0 arms X
  · exact measurable_const.mul (Finset.measurable_sum I fun z _=>measurable_const.indicator (measurable_hit_terminal z B))
  · intro ω
    change 0≤k*spanRootCount I B ω
    rw [spanRootCount_eq]
    exact mul_nonneg kp (Nat.cast_nonneg _)
  · intro ω
    change k*spanRootCount I B ω≤_
    rw [spanRootCount_eq]
    apply mul_le_mul_of_nonneg_left _ kp
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨zi,y,walk,yb⟩:=Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨zi,y,separated z zi y yb,walk⟩

#print axioms measurable_hit_terminal
#print axioms true_guard_second_moment
end KiwiLean.R404.Triangular.RecordCross
end
