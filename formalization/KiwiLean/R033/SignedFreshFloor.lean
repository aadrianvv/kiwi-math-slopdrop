import KiwiLean.R033.SignedFreshDecay
import KiwiLean.R007.CountableAssociation

/-! A fresh slab can be kept well below a prescribed compact threshold
and at the same time below an inverse-frequency barrier in the tail.
The two tests are decreasing in a family of positively correlated reads. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem fresh_signed_floor (F : FBM.{0} (1/2)) :
    ∀ᶠ M : ℝ in atTop, ∀ C : ℝ, 0 ≤ C →
      0 < F.μ.real {z | (∀ b : Bool, ∀ w ∈ Icc 0 M, signedSide b (freshSigned F z) w ≤ -C) ∧
        ∀ b : Bool, ∀ w ≥ M, (1+w) * signedSide b (freshSigned F z) w ≤ 1/8} := by
  let a : ℝ := 1/2
  have ap : 0 ≤ a := by norm_num [a]
  have lt : a < 1 := by norm_num [a]
  obtain ⟨D,H,dn,hp,eq⟩ := uniform_fresh_height F
  have sm := (signed_decay D (by norm_num : (0:ℝ)<1/2)).eventually_le_const
    (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 sm
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop M₀] with M mp high
  intro C cn
  let T := Icc 0 M
  let U := Ici M
  let _ : Nonempty T := ⟨⟨0,le_rfl,mp⟩⟩
  let _ : Nonempty U := ⟨⟨M,le_refl M⟩⟩
  let t := fun i : Bool × ℕ => (i.1,(denseSeq T i.2 : ℝ))
  let u := fun i : Bool × ℕ => (i.1,(denseSeq U i.2 : ℝ))
  let X := unitRightRead F lt.le 2
  have G : IsGaussianProcess X F.μ :=
    (smoothBrown_gaussian F lt.le).comp_right (fun i : Bool × ℝ => rightLoad i.1 i.2 1 2)
  have m (i) : Measurable (X i) := smoothBrown_meas F lt.le _
  have cen (i) : (∫ z, X i z ∂F.μ) = 0 := smoothBrown_centered F lt _
  have pos (i j) : 0 ≤ cov[X i,X j;F.μ] :=
    smoothBrown_nonnegative_covariance F lt (rightLoad i.1 i.2 1 2) (rightLoad j.1 j.2 1 2)
      (fun _ _ => (exp_pos _).le) (fun _ _ => (exp_pos _).le)
  obtain ⟨p,pp,_,floor⟩ := unit_right_floor F mp cn
  have left : 0 < F.μ.real {z | ∀ i, X (t i) z ≤ -C} :=
    pp.trans_le (floor ap le_rfl (by norm_num : (1:ℝ) ≤ 2) (by norm_num) t
      (fun i => (denseSeq T i.2).2))
  let c := fun i => (1/8) / (1 + (u i).2)
  have right : 0 < F.μ.real {z | ∀ i, X (u i) z ≤ c i} := by
    rw [←eq (sub_pos.mpr lt)] at hp
    apply hp.trans_le
    refine measureReal_mono ?_
    intro z hz i
    let w := (u i).2
    have wm : M ≤ w := (denseSeq U i.2).2
    have wp := mp.trans wm
    apply (le_div_iff₀' (by positivity : 0 < 1+w)).mpr
    change (1+w)*unitRightRead F lt.le 2 (i.1,w) z ≤ _
    rw [←fresh_signed_side]
    apply (fresh_signed_decay F z i.1 wp).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
      (exp_pos _).le).trans (hm w (high.trans wm))
  apply (mul_pos left right).trans_le
  apply (KiwiLean.R007.Gaussian.countable_association G m cen pos t u (fun _ => -C) c).trans
  refine measureReal_mono ?_
  rintro z ⟨hz,hz'⟩
  constructor
  · intro b w hw
    apply (denseRange_denseSeq T).induction_on
      (p:=fun x => signedSide b (freshSigned F z) x ≤ -C) ⟨w,hw⟩
      (isClosed_le ((signedSide b (freshSigned F z)).continuous.comp continuous_subtype_val)
        continuous_const)
    intro i
    rw [fresh_signed_side]
    exact hz (b,i)
  intro b w hw
  apply (denseRange_denseSeq U).induction_on
    (p:=fun x => (1+(x:ℝ))*signedSide b (freshSigned F z) x ≤ 1/8) ⟨w,hw⟩
    (isClosed_le ((continuous_const.add continuous_subtype_val).mul
      ((signedSide b (freshSigned F z)).continuous.comp continuous_subtype_val)) continuous_const)
  intro i
  rw [fresh_signed_side]
  have wp : 0 ≤ (denseSeq U i : ℝ) := mp.trans (denseSeq U i).2
  exact (le_div_iff₀' (by positivity : 0 < 1+(denseSeq U i : ℝ))).mp (hz' (b,i))

#print axioms fresh_signed_floor
end KiwiLean.R033
