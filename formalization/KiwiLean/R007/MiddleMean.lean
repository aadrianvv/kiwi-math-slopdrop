import KiwiLean.R007.MiddlePath

/-! # Uniform first moment for the common cut envelope -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Moments
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ} {M : ℝ}

def letters (hM : 0 < M) (m : ℕ) (x : Fin w → ℕ) (i : Fin w) :=
  cellSize M (m+i.val) * centeredGeo (geomSuccess (boltzTilt M hM) (m+i.val)) (x i)

theorem prefix_expect (hM : 0 < M) (m : ℕ) (hw : 0 < w) (t : Fin (w+1)) :
    let μ := tailWingLaw (boltzTilt M hM) m w
    let F (x : Fin w → ℕ) := |cum (letters hM m x) t|
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ √(w:ℝ)*prefixMomentConstant 2 := by
  intro μ F
  let h (i : ℕ) := cellSize M (m+i)
  have hp (i : ℕ) : 0 < h i := by unfold h cellSize; positivity
  let p := fun i => expSuccess (h i) (hp i)
  let s := √(w:ℝ)
  have sp : 0 < s := by unfold s; positivity
  have ht := Nat.le_of_lt_succ t.isLt
  let ν := geometricChunk p (fun i => h i / s) t.val
  let g (x : Fin w → ℕ) := centeredStatistic (fun i : Fin t.val => p i.val)
    (fun i => h i.val/s) (keepPrefix ht x)
  have he (i : ℕ) : geomSuccess (boltzTilt M hM) (m+i) = p i :=
    boltzmann_success_as_exp M hM (m+i)
  have hl : HasLaw g ν μ := by
    have hk : MeasurePreserving (keepPrefix (E:=ℕ) ht) μ (blockLaw (fun i => p i.val)) := by
      unfold μ tailWingLaw
      simp_rw [he]
      exact keep_prefix_law ht (fun i : Fin w => geometricMeasure (p i.val))
    exact ((physical_letter_statistic p (fun i => h i/s) t.val).comp hk).hasLaw
  have hg (x : Fin w → ℕ) : F x = s*|g x| := by
    rw [←abs_of_pos sp,←abs_mul]
    unfold F g centeredStatistic cum
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [letters,he]
    change h i.val * centeredGeo (p i.val) (keepPrefix ht x i) = _
    field_simp
  have hb := true_geometric_prefix_moment h hp hw 2 le_rfl (by decide) ht
  have hi : Integrable (fun x => |g x|^2) μ :=
    hl.integrable_comp (f:=fun z : ℝ => |z|^2) hb.1
  have hu : (∫ x, |g x|^2 ∂μ) = Moments.moment ν 2 :=
    hl.integral_comp (f:=fun z : ℝ => |z|^2) (by fun_prop)
  have hj : Integrable (fun x => 1+|g x|^2) μ := (integrable_const _).add hi
  have hm (x : Fin w → ℕ) : |g x| ≤ 1+|g x|^2 := by nlinarith [sq_nonneg (|g x|-1)]
  have hi' : Integrable (fun x => |g x|) μ :=
    hj.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hm x)
  simp_rw [hg]
  refine ⟨by rw [show F = _ from funext hg]; exact hi'.const_mul _,?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ sp.le
  apply (integral_mono hi' hj hm).trans
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,hu]
  exact hb.2

def calm (hM : 0 < M) (m w : ℕ) (A : ℝ) :=
  {x : Fin w → ℕ | bill m (letters hM m x) ≤ A*√(w:ℝ)}

theorem calm_price (hM : 0 < M) (m : ℕ) (hw : 0 < w) {A : ℝ} (ha : 0 < A) :
    (tailWingLaw (boltzTilt M hM) m w).real (calm hM m w A)ᶜ ≤
      ((1+(w:ℝ)/m)*prefixMomentConstant 2)/A := by
  let μ := tailWingLaw (boltzTilt M hM) m w
  let F (i : Fin (w+1)) (x : Fin w → ℕ) := |cum (letters hM m x) i|
  let G (x : Fin w → ℕ) := bill m (letters hM m x)
  have hi (i : Fin (w+1)) : Integrable (F i) μ := (prefix_expect hM m hw i).1
  have hj : Integrable (fun x => ∑ i : Fin w, F i.succ x) μ :=
    integrable_finsetSum _ (fun i _ => hi i.succ)
  have hg : Integrable G μ := (hi (Fin.last w)).add (hj.div_const _)
  have hu : (∫ x, G x ∂μ) ≤ √(w:ℝ)*((1+(w:ℝ)/m)*prefixMomentConstant 2) := by
    unfold G bill
    rw [integral_add (hi (Fin.last w)) (hj.div_const _),integral_div,
      integral_finsetSum _ (fun i _ => hi i.succ)]
    apply (add_le_add (prefix_expect hM m hw (Fin.last w)).2
      (div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
        (fun i _ => (prefix_expect hM m hw i.succ).2)) (Nat.cast_nonneg m))).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => show 0 ≤ G x by unfold G bill; positivity)) hg (A*√(w:ℝ))
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ (show 0 < √(w:ℝ) by positivity)
  apply le_trans _ (hh.trans hu)
  rw [mul_comm _ A,←mul_assoc,mul_comm (√(w:ℝ)) A]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => (lt_of_not_ge (show ¬ G x ≤ A*√(w:ℝ) from hx)).le))
    (by positivity)

#print axioms calm_price
end KiwiLean.R007.Switch.Low.Middle
