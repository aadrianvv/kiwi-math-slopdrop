import KiwiLean.R033.FourPriceRateCap
import KiwiLean.R033.PhysicalConfigTags

/-! The subquadratic price for the exact tag locations on the joint
coupled sample. The four barriers may depend on every tag. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss

def escapeWindow (h : ℕ) := Set.Icc (log 2) (log ((h:ℝ)+2))

theorem escapeWindow_nonempty (h : ℕ) : (escapeWindow h).Nonempty :=
  nonempty_Icc.mpr (log_le_log (by norm_num) (by simp))

theorem escapeWindow_band (h : ℕ) : ∀ t ∈ escapeWindow h, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2 :=
  fun _ ht => ⟨(log_le_iff_le_exp (by norm_num)).mp ht.1,
    (le_log_iff_exp_le (by positivity)).mp ht.2⟩

def escapeWall (F : FBM (1/2)) (h : ℕ) (k : Fin 4 → ℝ → ℝ) :=
  coupledFour F (fun i (y : DyadicWorld F) => (y i).1) h (fun _ => escapeWindow h) k

def gradeWall {h : ℕ} (f : ℝ → ℝ) (v : KacTag h → ℝ) (c : KacTag h → Option ℕ)
    (i : Fin 4) (t : ℝ) : ℝ :=
  f t + sharpAdded (selectedLevels c) (levelUpper v c) (tagCenter h) i t

theorem gradeWall_cont {h : ℕ} {f : ℝ → ℝ} (cf : Continuous f) (v : KacTag h → ℝ)
    (c : KacTag h → Option ℕ) (i : Fin 4) : Continuous (gradeWall f v c i) :=
  cf.add (continuous_finsetSum _ (fun _ _ => continuous_const.mul (blockProfile_continuous _)))

theorem gradeWall_nonneg {h : ℕ} {f : ℝ → ℝ} (fp : ∀ t ∈ escapeWindow h, 0 ≤ f t)
    {v : KacTag h → ℝ} (vp : ∀ i, 0 < v i) (c : KacTag h → Option ℕ)
    (i : Fin 4) (t : ℝ) (ht : t ∈ escapeWindow h) : 0 ≤ gradeWall f v c i t :=
  add_nonneg (fp t ht) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (level_upper_pos v vp c j) (blockProfile_positive ..).le)

theorem escape_gaussian_price (L : PathLaw stationary)
    (cap : ∃ b : ℝ, b ≤ 1/4 ∧ HasRate L.samples L.μ b)
    (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {h : ℕ}, 2 ≤ h →
      ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ escapeWindow h, 0 ≤ f t) →
      ∀ v : KacTag h → ℝ, (∀ i, 0 < v i) → ∀ c : KacTag h → Option ℕ,
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (escapeWall F h (gradeWall f v c)) ≤
        (∏ i ∈ selectedLevels c, K*(1+levelUpper v c i)^(13/8:ℝ)) *
          V.real (escapeWall F h (fun _ => f)) := by
  obtain ⟨K,kp,price⟩ := four_price_of_rate_cap L cap
  refine ⟨K,kp,?_⟩
  intro h wh f cf fp v vp c V
  let e := fun (i : ℕ) (z : DyadicWorld F) => (z i).1
  have I : iIndepFun e W :=
    ind.comp (fun i (x : SignBlock F (2^i)) => x.1) (fun _ => measurable_fst)
  obtain ⟨Q,wall⟩ := actual_coupled_four_law F W e I noise h
  let S := fun _ : Fin 4 => escapeWindow h
  have ne (i : Fin 4) : (S i).Nonempty := escapeWindow_nonempty h
  unfold V escapeWall
  rw [(wall S _ ne (gradeWall_cont cf v c)).2,(wall S (fun _ => f) ne (fun _ => cf)).2]
  apply price (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (show 2*2 ≤ h+2 by omega) : 2*2 ≤ (h:ℝ)+2)
    (fun _ => Q) S ne (fun _ => escapeWindow_band h) (selectedLevels c)
    (levelUpper v c) (tagCenter h) tagFlip (level_upper_pos v vp c) _
    (fun _ => f) (fun _ => cf) (fun _ => fp)
  intro j i hi t ht
  rw [tag_terminal j i hi]
  exact ht.2

#print axioms escape_gaussian_price
end KiwiLean.R033
