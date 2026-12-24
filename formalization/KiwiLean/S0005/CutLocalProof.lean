import KiwiLean.S0005.CutLocal
import KiwiLean.S0005.CutPrefix

/-! S0005. Local cut times with positive probability. The bounded prefix
contains a genuine separating point, and the final quarter of the path
moves out to a specified annulus while preserving that separation. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

variable {p : ℝ → ℂ} {a K : ℝ}

private theorem first_arc (hp : Continuous p) (hz : p 0 = 0)
    (h : p ∈ block 0 (3/4) (tube 0 0 K)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/4)) :
    ‖p t‖ ≤ 2*K := by
  obtain ⟨s,hs,e⟩ := piece_value p (by norm_num) ht
  have H := tube_criterion (piece_cont hp 0 (3/4)) (show piece 0 (3/4) p ∈ tube 0 0 K from h) hs
  simp only [zero_mul,sub_zero] at H
  rw [hz,sub_zero] at e
  have u : Real.sqrt (3/4-0) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (show (3:ℝ)/4-0 ≤ 1 by norm_num)).trans_eq Real.sqrt_one
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) u).trans ?_
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [H.1,H.2])

private theorem final_arc (hp : Continuous p) (ha : 0 ≤ a)
    (h : p ∈ block (3/4) 1 (tube (6*a) 0 (1/10))) :
    ‖p 1 - p (3/4) - (3*a:ℝ)‖ ≤ 1 ∧
    ∀ v ∈ Icc (3/4:ℝ) 1, -(1/10) ≤ (p v).re - (p (3/4)).re := by
  obtain ⟨⟨U,V,X,Y⟩,G⟩ := tube_bounds (show (0:ℝ) < 1/2 by norm_num)
    (a:=3/4) (b:=1) (by norm_num) hp (x:=6*a) (y:=0) h
  constructor
  · have re : |(p 1 - p (3/4) - (3*a:ℝ)).re| ≤ 1/2 := by
      simp only [Complex.sub_re,Complex.ofReal_re,abs_le]
      constructor <;> linarith
    have im : |(p 1 - p (3/4) - (3*a:ℝ)).im| ≤ 1/2 := by
      simp only [Complex.sub_im,Complex.ofReal_im,abs_le]
      constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  intro v hv
  have k := (G v hv).1
  rw [min_eq_left (by positivity)] at k
  linarith

private theorem terminal_bounds (hp : Continuous p) (hz : p 0 = 0) (hK : 0 ≤ K) (e : a = 2*K+2)
    (first : p ∈ block 0 (3/4) (tube 0 0 K))
    (last : p ∈ block (3/4) 1 (tube (6*a) 0 (1/10))) :
    2*a ≤ ‖p 1‖ ∧ ‖p 1‖ ≤ 4*a := by
  have ha : 0 ≤ a := by linarith
  have A := first_arc hp hz first (t:=3/4) ⟨by norm_num,le_rfl⟩
  have B := (final_arc hp ha last).1
  have d : ‖p 1 - (3*a:ℝ)‖ ≤ 2*K+1 := by
    rw [show p 1 - (3*a:ℝ) = p (3/4) + (p 1 - p (3/4) - (3*a:ℝ)) by abel]
    exact (norm_add_le ..).trans (add_le_add A B)
  have f := (abs_norm_sub_norm_le (p 1) ((3*a:ℝ):ℂ)).trans d
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),abs_le] at f
  constructor <;> linarith

private theorem preserves {P : Plan} {t : ℝ} (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (ha : 0 ≤ a)
    (last : p ∈ block (3/4) 1 (tube (6*a) 0 (1/10))) :
    ∀ u ∈ Icc 0 t, ∀ v ∈ Icc t 1, p u = p v → u = t ∧ v = t := by
  intro u hu v hv e
  have U : t-u ∈ Icc 0 t := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have l (h' : u < t) : (p u).re < (p t).re := by
    have k := Plan.left_pos hp ht h (u:=t-u) ⟨sub_pos.mpr h',U.2⟩
    rw [L,sub_sub_cancel,Complex.sub_re] at k
    linarith
  rcases hv.1.eq_or_lt with rfl | hv'
  · exact ⟨hu.2.eq_or_lt.resolve_right (fun k => (l k).ne (congrArg Complex.re e)),rfl⟩
  exfalso
  rcases le_total v (3/4) with k|k
  · have z := Plan.avoid hp ht h U (v:=v-t) ⟨sub_pos.mpr hv',by linarith⟩
    rw [L,Rgt,sub_sub_cancel,add_sub_cancel,e] at z
    exact z (by abel)
  have z := Plan.outer_right hp ht h (v:=3/4-t) ⟨by linarith [ht.2,P.R_zero],le_rfl⟩
  rw [Rgt,add_sub_cancel,Complex.sub_re] at z
  have q : (p u).re ≤ (p t).re := hu.2.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun d => (l d).le)
  linarith [(final_arc hp ha last).2 _ ⟨k,hv.2⟩,congrArg Complex.re e]

theorem local_cut [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : Brownian μ W) : LocalCut μ W := by
  obtain ⟨P,g⟩ := Plan.exists_good h
  obtain ⟨K,hK⟩ := P.launch_pos h g
  let a := 2*(K:ℝ)+2
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨a,ha,P.launch K a,P.launch_meas ..,hK,?_⟩
  rintro p ⟨⟨f,first⟩,last⟩ hp hz
  obtain ⟨t,ht,H⟩ := P.compact hp f
  refine ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_,
    terminal_bounds hp hz (Nat.cast_nonneg K) rfl first last,
    preserves hp ht H (zero_le_one.trans ha) last⟩
  intro u hu
  exact (first_arc hp hz first (t:=u) ⟨hu.1,by linarith [hu.2,ht.2]⟩).trans
    (le_add_of_nonneg_right (by norm_num))

#print axioms local_cut
end KiwiLean.S0005.Cut
