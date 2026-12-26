import KiwiLean.R033.SignedLaplaceFresh
import KiwiLean.R033.CurveWallContact

/-! No tangency for a fresh terminal slab and an arbitrary continuous
threshold on a compact nonnegative frequency interval. This includes
both endpoints of the test interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def compactSignedContact (K : ℝ) (g : C(ℝ,ℝ)) : Set C(ℝ,ℝ) :=
  terminalTest 0 K g \ {y | ∀ w ∈ Icc 0 K, y w < g w}

theorem compactSignedStrict_open (K : ℝ) (g : C(ℝ,ℝ)) :
    IsOpen {y : C(ℝ,ℝ) | ∀ w ∈ Icc 0 K, y w < g w} := by
  let f := fun y : C(ℝ,ℝ) => y - g
  have cf : Continuous f := continuous_id.sub continuous_const
  have E : {y : C(ℝ,ℝ) | ∀ w ∈ Icc 0 K, y w < g w} =
      f ⁻¹' {y : C(ℝ,ℝ) | MapsTo y (Icc 0 K) (Iio 0)} := by
    ext y
    simp [f,MapsTo,sub_neg]
  rw [E]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).preimage cf

theorem compactSignedContact_meas (K : ℝ) (g : C(ℝ,ℝ)) :
    MeasurableSet (compactSignedContact K g) :=
  (terminalTest_meas ..).diff (compactSignedStrict_open K g).measurableSet

theorem freshSigned_contact_null (F : FBM.{0} (1/2)) {K : ℝ} (kp : 0 ≤ K) (g : C(ℝ,ℝ)) :
    F.μ {z | freshSigned F z ∈ compactSignedContact K g} = 0 := by
  let T := Icc 0 K
  let _ : Nonempty T := ⟨⟨0,le_rfl,kp⟩⟩
  let t := fun i : ℕ => (denseSeq T i : ℝ)
  let v := fun i : ℕ => (false,t i)
  have loc (i) : (v i).2 ∈ Icc 0 K := (denseSeq T i).2
  let a : ℝ := 1/2
  have ap : 0 ≤ a := by norm_num [a]
  have lt : a < 1 := by norm_num [a]
  let X := fun i : ℕ => unitRightRead F lt.le 2 (v i)
  have G : IsGaussianProcess X F.μ :=
    (smoothBrown_gaussian F lt.le).comp_right (fun i => rightLoad false (t i) 1 2)
  have m (i) : Measurable (X i) := smoothBrown_meas F lt.le _
  have cen (i) : (∫ z, X i z ∂F.μ) = 0 := smoothBrown_centered F lt _
  obtain ⟨c,hc⟩ := (isCompact_Icc.image g.continuous : IsCompact (g '' T)).bddBelow
  obtain ⟨p,pp,_,floor⟩ := unit_right_floor F kp (le_max_left 0 (1-c))
  have pf : 0 < F.μ.real {z | ∀ i, X i z ≤ g (t i) - 1} := by
    refine pp.trans_le ((floor ap le_rfl (by norm_num : (1:ℝ) ≤ 2) (by norm_num) v loc).trans
      (measureReal_mono ?_))
    intro z hz i
    have low : c ≤ g (t i) := hc ⟨t i,loc i,rfl⟩
    exact (hz i).trans (by linarith only [low,le_max_right 0 (1-c)])
  apply measure_mono_null _ (gaussian_curve_null G m cen (fun i => g (t i)) pf)
  intro z hz
  have E (i) : X i z = freshSigned F z (t i) := ((firstUnit_read F z).2 _).symm
  constructor
  · intro i
    rw [E]
    exact hz.1 _ (loc i)
  intro n strict
  apply hz.2
  intro w hw
  have gap : freshSigned F z w ≤ g w - 1/((n:ℝ)+1) := by
    apply (denseRange_denseSeq T).induction_on
      (p:=fun x => freshSigned F z x ≤ g x - 1/((n:ℝ)+1)) ⟨w,hw⟩
      (isClosed_le ((freshSigned F z).continuous.comp continuous_subtype_val)
        ((g.continuous.comp continuous_subtype_val).sub continuous_const))
    intro i
    exact (E i).symm.trans_le (strict i)
  exact gap.trans_lt (sub_lt_self _ (by positivity))

#print axioms freshSigned_contact_null
end KiwiLean.R033
