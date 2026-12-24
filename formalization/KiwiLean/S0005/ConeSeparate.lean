import KiwiLean.S0005.ConePaths

/-! # No subarc with equal ends inside a translated wedge -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory ProbabilityTheory Set Filter Cut Real
set_option autoImplicit false

def NoPocket (K : ℝ) (w : PathSpace) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ¬ pocket K w u v

def fixedLevel (W : ℝ → PathSpace → ℂ) (w : PathSpace) (x K : ℝ) : Prop :=
  ∃ t ∈ Ioc (0:ℝ) 1, (W t w).re = x ∧
    ∀ u ∈ Icc 0 t, (W t w).re ≤ (W u w).re ∧
      |(W u w - W t w).im| ≤ K * (W u w - W t w).re

variable {a b x K : ℝ} {w : PathSpace}

theorem branch_level (hb : b < 1) (hx : x ≠ 0) (m : x ∈ levels K (branchPath b 1 w)) :
    x < 0 ∧ fixedLevel (segment readPath b 1) w ((√(1-b))⁻¹*x) K := by
  obtain ⟨t,r,e⟩ := m
  have z : branchPath b 1 w 0 = 0 := by simp [branch_apply]
  have low := (r 0 (show (0:unitInterval) ≤ t from t.2.1)).1
  rw [z,Complex.sub_re,e,Complex.zero_re] at low
  have neg : x < 0 := lt_of_le_of_ne (by linarith) hx
  have nz : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun he => by
    have eq : t = 0 := Subtype.ext he.symm
    rw [eq,z,Complex.zero_re] at e
    exact hx e.symm)
  let d := (√(1-b))⁻¹
  have dp : 0 < d := by unfold d; positivity
  have step (i : unitInterval) : segment readPath b 1 i w = (d:ℂ)*branchPath b 1 w i := by
    rw [branch_apply]
    simp [d,segment]
  refine ⟨neg,t,⟨nz,t.2.2⟩,?_,?_⟩
  · rw [step,Complex.re_ofReal_mul,e]
  intro u hu
  let i : unitInterval := ⟨u,hu.1,hu.2.trans t.2.2⟩
  have ⟨re,im⟩ := r i hu.2
  change (segment readPath b 1 t w).re ≤ (segment readPath b 1 i w).re ∧
    |(segment readPath b 1 i w - segment readPath b 1 t w).im| ≤
      K * (segment readPath b 1 i w - segment readPath b 1 t w).re
  rw [step,step,← mul_sub,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.re_ofReal_mul,abs_mul,abs_of_pos dp,mul_left_comm K]
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp re) dp.le,mul_le_mul_of_nonneg_left im dp.le⟩

variable {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    (h : Brownian ν readPath)
    (fixed : ∀ W, Brownian ν W → ∀ x : ℝ, x < 0 → ∀ᵐ f ∂ν, ¬ fixedLevel W f x K)
include h fixed

theorem separate (hk : 0 ≤ K) (ha : 0 ≤ a) (ab : a < b) (hb : b < 1) :
    ∀ᵐ w ∂ν, ¬ collision K (branches a b w) (readPath b w - readPath a w) := by
  have p := branches_meas ha hb.le
  have mp := p.mono (sup_le (win_le h _ _) (win_le h _ _)) le_rfl
  have q : Measurable[window readPath a b] (readPath b - readPath a) :=
    win_diff ⟨ab.le,le_rfl⟩ ⟨le_rfl,ab.le⟩
  have i : IndepFun (branches a b) (readPath b - readPath a) ν :=
    indep_of_indep_of_le (win_sides h le_rfl ha ab hb le_rfl) p.comap_le q.comap_le
  apply no_collision hk (sub_pos.mpr ab) mp
    ((read_meas b).sub (read_meas a)) (h.increment ha ab hb.le) i
  intro x hx
  by_cases neg : x < 0
  · have l := mul_neg_of_pos_of_neg (inv_pos.mpr (sqrt_pos.mpr (sub_pos.mpr hb))) neg
    filter_upwards [fixed _ (h.segment (ha.trans ab.le) hb le_rfl) _ l] with f bad y
    exact bad (branch_level hb hx y).2
  exact ae_of_all _ fun f y => neg (branch_level hb hx y).1

theorem pocket_null (hk : 0 ≤ K) : ∀ᵐ w ∂ν, NoPocket K w := by
  have e : ∀ᵐ w ∂ν, ∀ a b : ℚ, 0 ≤ (a:ℝ) → (a:ℝ) < b → (b:ℝ) < 1 →
      ¬ collision K (branches a b w) (readPath b w - readPath a w) := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    by_cases ok : 0 ≤ (p:ℝ) ∧ (p:ℝ) < q ∧ (q:ℝ) < 1
    · exact (separate h fixed hk ok.1 ok.2.1 ok.2.2).mono fun _ m _ _ _ => m
    exact ae_of_all _ fun _ a b c => (ok ⟨a,b,c⟩).elim
  filter_upwards [e] with f g
  intro u v hu uv hv p
  obtain ⟨x,ux,xv⟩ := exists_rat_btwn uv
  obtain ⟨y,xy,yv⟩ := exists_rat_btwn xv
  exact g x y (hu.trans ux.le) xy (yv.trans_le hv) (pocket_collision p hu hv ux xy yv)

#print axioms pocket_null
end KiwiLean.S0005.Ends
