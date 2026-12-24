import KiwiLean.S0002.AntipodalExtension
import KiwiLean.S0002.ArclengthSpeed
import KiwiLean.S0002.RectifiableArclength
import KiwiLean.S0002.RadialPullback

/-! Every rectifiable antipodal half-path on the round sphere has a genuine
constant-round-speed, globally antiperiodic doubled parametrization.
All physical image variations for which antipodes are an isometry are
preserved exactly, even if the input half-path makes pauses. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory _root_.KiwiLean.S0002.Pullback
open scoped ENNReal NNReal
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [PseudoEMetricSpace Y]

theorem rectifiable_loop {a b : ℝ} (hab : a≤b) (f : ℝ→E) (fc : ContinuousOn f (Icc a b))
    (fb : BoundedVariationOn f (Icc a b)) (unit : ∀t∈Icc a b,‖f t‖=1) (anti : f b= -f a) :
    ∃ c : RoundSpeedLoop E, ∀(P : E→Y), (∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y)) →
      eVariationOn (P ∘ c.curve) (Icc 0 (2*π))=2*eVariationOn (P∘f) (Icc a b) := by
  obtain ⟨z⟩ := exists_factor hab f fc fb
  have A : a∈Icc a b := left_mem_Icc.mpr hab
  have B : b∈Icc a b := right_mem_Icc.mpr hab
  let L := clock f a b b
  have ca : clock f a b a=0 := variationOnFromTo.self ..
  have apos : 0<L := by
    have d := dist_le_clock hab fb A B
    have pos : 0<dist (f a) (f b) := by
      rw [anti,dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,unit a A,mul_one];norm_num
    have mono := z.monotone A B hab
    rw [ca] at d mono
    change 0≤L at mono
    change dist (f a) (f b) ≤ dist (0:ℝ) L at d
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg mono] at d
    exact pos.trans_le d
  let k := L/π
  have kp : 0<k := div_pos apos pi_pos
  let K : ℝ≥0 := ⟨k,kp.le⟩
  let σ (t : ℝ) := k*t
  have m : MonotoneOn σ (Icc 0 π) := fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h kp.le
  have s0 : σ 0=0 := mul_zero _
  have sπ : σ π=L := div_mul_cancel₀ _ pi_ne_zero
  have im : σ '' Icc 0 π=Icc 0 L := by
    rw [(show ContinuousOn σ (Icc 0 π) by unfold σ;fun_prop).image_Icc_of_monotoneOn pi_pos.le m,s0,sπ]
  have ins {t : ℝ} (ht : t∈Icc 0 π) : σ t∈Icc 0 L := by rw [←im];exact mem_image_of_mem σ ht
  let h := z.curve∘σ
  have h0 : h 0=f a := by
    have q := z.factor A;change z.curve (clock f a b a)=_ at q
    simpa [h,s0,ca] using q
  have hπ : h π=f b := by change z.curve (σ π)=_;rw [sπ];exact z.factor B
  have ha : h π= -h 0 := by rw [hπ,h0,anti]
  have h1 (t : ℝ) (ht : t∈Icc 0 π) : ‖h t‖=1 := by
    have T := ins ht
    rw [←z.image] at T
    obtain ⟨x,hx,hx'⟩ := T
    change ‖z.curve (σ t)‖=1
    rw [←hx',show z.curve (clock f a b x)=f x from z.factor hx,unit x hx]
  have lip : LipschitzOnWith K h (Icc 0 π) := by
    rw [lipschitzOnWith_iff_dist_le_mul];intro x hx y hy
    have M := z.lip.dist_le_mul (σ x) (ins hx) (σ y) (ins hy)
    have kcoe : (K:ℝ)=k := rfl
    rw [kcoe]
    change dist (z.curve (σ x)) (z.curve (σ y))≤k*dist x y
    calc
      _ ≤ dist (σ x) (σ y) := by simpa only [NNReal.coe_one,one_mul] using M
      _ = k*dist x y := by rw [Real.dist_eq,Real.dist_eq]; dsimp [σ]; rw [←mul_sub,abs_mul,abs_of_pos kp]
  let w := alternating pi_pos h
  have lip' : LipschitzOnWith K w (Icc 0 (2*π)) := alternating_lip pi_pos h ha lip
  have both (P : E→Y) (ev : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y)) :
      eVariationOn (P∘w) (Icc 0 (2*π))=2*eVariationOn (P∘f) (Icc a b) := by
    rw [alternating_variation pi_pos h ha P ev,z.all_image_lengths P]
    change 2*eVariationOn ((P∘z.curve)∘σ) (Icc 0 π)=_
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ m,im]
  have hl : eVariationOn w (Icc 0 (2*π))=ENNReal.ofReal ((K:ℝ)*(2*π-0)) := by
    have V := alternating_variation pi_pos h ha (id : E→E) (fun x y ↦ by simp)
    change eVariationOn w (Icc 0 (2*π))=2*eVariationOn (z.curve∘σ) (Icc 0 π) at V
    rw [V,eVariationOn.comp_eq_of_monotoneOn _ _ m,im,z.variation]
    change (2:ℝ≥0∞)*ENNReal.ofReal L=ENNReal.ofReal (k*(2*π-0))
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    have T : k*π=L := sπ
    linarith only [T]
  have sp := speed_of_length (by positivity : 0≤2*π) lip' hl
  refine ⟨⟨w,?_,alternating_anti pi_pos h,alternating_unit pi_pos h h1,k,kp,sp⟩,both⟩
  exact (show LipschitzOnWith K w (uIcc 0 (2*π)) by rwa [uIcc_of_le (by positivity)]).absolutelyContinuousOnInterval

#print axioms rectifiable_loop
end
end KiwiLean.S0002.Arclength
