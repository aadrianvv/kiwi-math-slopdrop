import KiwiLean.R033.DoubleAuxiliary

/-! Outside a compact joining interval the opposite window and the
free stationary path both fit below an exponential margin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem double_edge_estimate {R t : ℝ} (rp : 0 ≤ R) (tp : 0 ≤ t) :
    (∀ a x : ℝ, a ≤ 1 → x ≤ -(2*exp 1*R*exp (-t/2)) →
      edge t a * x ≤ -2*(R*exp (-t/2))) ∧
    (∀ s a x : ℝ, 0 ≤ a → x ≤ R*exp (-t/2) →
      edge s a * x ≤ R*exp (-t/2)) ∧
    (∀ x : ℝ, x ≤ R*exp (t/2) → edge (-t) (exp 0) * x ≤ R*exp (-t/2)) := by
  refine ⟨?_,?_,?_⟩
  · intro a x au xu
    have low : exp (-1) ≤ edge t a := by
      apply exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg ((mul_le_of_le_one_right (exp_pos _).le au).trans
        (exp_le_one_iff.mpr (neg_nonpos.mpr tp)))
    refine ((mul_le_mul_of_nonneg_left xu (edge_pos ..).le).trans
      (mul_le_mul_of_nonpos_right low (neg_nonpos.mpr (by positivity)))).trans_eq ?_
    rw [exp_neg 1]
    field_simp
  · intro s a x ap xu
    exact (mul_le_mul_of_nonneg_left xu (edge_pos ..).le).trans
      (mul_le_of_le_one_left (by positivity) (edge_at_most_one s ap))
  intro x xu
  apply (mul_le_mul_of_nonneg_left xu (edge_pos ..).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ rp
  rw [edge,exp_zero,mul_one,neg_neg,←exp_add,exp_le_exp]
  linarith only [add_one_le_exp t]

def doubleEndGood (F : FBM (1/2)) (l : ℝ) (K : ℕ) (J R : ℝ) : Set (Fin K → F.Ω) :=
  {w | reverseWindowHeight F l 0 K 0 w ≤ R ∧
    ∀ t ∈ Icc l (-J), reverseWindowHistory F l 0 K w 0 t ≤ -(2*exp 1*R*exp (t/2))}

theorem double_edges (F : FBM.{0} (1/2)) (G : PathLaw stationary) {l J R : ℝ} {K : ℕ}
    (ln : l ≤ 0) (jp : 0 ≤ J) (rp : 0 ≤ R) {z : DoubleWorld F G K}
    (left : z.1.1 ∈ doubleEndGood F l K J R) (right : z.1.2 ∈ doubleEndGood F l K J R)
    (env : z.2 ∈ exteriorEnvelope G R) (ref : z.2 ∈ exteriorEnvelope (reflectStationary G) R)
    (core : doubleWindow F G l K z ∈ doubleTest (exp l) J) :
    z ∈ doublePass F G l K := by
  have far (t : ℝ) (jt : J ≤ t) (tl : t ≤ -l) :
      doubleRead (exp l) (doubleWindow F G l K z) (-t) ≤ 0 ∧
      doubleRead (exp l) (doubleWindow F G l K z) t ≤ 0 := by
    have tp := jp.trans jt
    have tn := neg_nonpos.mpr tp
    have test : -t ∈ Icc l (-J) := ⟨le_neg.mp tl,neg_le_neg jt⟩
    obtain ⟨main,side,tail⟩ := double_edge_estimate rp tp
    have a := (exp_le_one_iff.mpr ln)
    have b := (exp_le_one_iff.mpr (le_refl (0:ℝ)))
    have low (w) (h : w ∈ doubleEndGood F l K J R) :
        reverseWindowHistory F l 0 K w 0 t ≤ R*exp (-t/2) := by
      have u := reverseWindow_low F l 0 K 0 w t (by simpa [reverseClock] using tp)
      apply (le_abs_self _).trans
      simp only [reverseClock,Nat.cast_zero,zero_mul,sub_zero] at u
      exact u.trans (mul_le_mul_of_nonneg_right h.1 (exp_pos _).le)
    have g := exteriorEnvelope_abs G env _ tn
    have r := exteriorEnvelope_abs (reflectStationary G) ref _ tn
    rw [neg_neg] at g
    change |G.X (- -t) z.2| ≤ R*exp (- -t/2) at r
    rw [neg_neg] at r
    have g₁ := tail _ ((le_abs_self _).trans g)
    have g₂ := tail _ ((le_abs_self _).trans r)
    let e := exp 0
    have ln := main _ _ a (left.2 _ test)
    have lp := side (-t) _ _ (exp_pos l).le (low _ left)
    have rn := main _ _ b (right.2 _ test)
    have rp' := side (-t) _ _ (exp_pos 0).le (low _ right)
    have ga := side t _ _ (exp_pos 0).le g₁
    have gb := side t _ _ (exp_pos 0).le g₂
    constructor
    · simp only [doubleRead,doubleWindow,neg_neg,mul_add]
      change edge t (exp l) * reverseWindowHistory F l 0 K z.1.1 0 (-t) +
        (edge (-t) e * reverseWindowHistory F l 0 K z.1.2 0 t +
        edge (-t) e * (edge t e * G.X t z.2)) ≤ 0
      unfold e
      rw [mul_left_comm (edge (-t) _) (edge t _)]
      linarith only [ln,rp',gb]
    simp only [doubleRead,doubleWindow,mul_add]
    change edge (-t) (exp l) * reverseWindowHistory F l 0 K z.1.1 0 t +
      (edge t e * reverseWindowHistory F l 0 K z.1.2 0 (-t) +
      edge t e * (edge (-t) e * G.X (-t) z.2)) ≤ 0
    unfold e
    linarith only [lp,rn,ga]
  intro t ht
  rw [neg_neg] at ht
  rcases le_total t (-J) with h|h
  · simpa only [neg_neg] using (far (-t) (le_neg.mpr h) (neg_le_neg ht.1)).1
  rcases le_total t J with b|b
  · exact core t ⟨h,b⟩
  exact (far t b ht.2).2

#print axioms double_edges
end KiwiLean.R033
