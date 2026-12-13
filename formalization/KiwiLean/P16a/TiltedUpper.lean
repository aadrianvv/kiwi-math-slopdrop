module

public import KiwiLean.P16a.TiltedLarge
public import KiwiLean.P16a.TiltedSmall
public import KiwiLean.P16a.TiltedLabels
public import KiwiLean.P16a.TiltedArithmetic

/-! A common witness size in the supercritical range. We select labels
of one size, then take twice as many labels when those labels are
singletons. One spare slot covers the last lifted pair. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Finset Tilted
open scoped Nat.Prime

theorem tilted_upper :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let d := max (shiftedExponent n t) ((J+log J)/2)
      0.505*L ≤ log t → (f (π n+t) n:ℝ) ≤ exp 11000 * exp d := by
  classical
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tilted_parameters,tilted_labels,Tilted.small,
    Tilted.large (ι := Finset ℕ),(tendsto_log_atTop.comp hL).eventually_ge_atTop 2]
    with n hparams hlabels hsmall hlarge hj t ht htn L J d hlog
  let U := log ((n:ℝ)/t)
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have htn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  have he : L-U = log t := by
    unfold L U
    rw [log_div (ht'.trans_le htn').ne' ht'.ne', sub_sub_cancel]
  have he' : exp (L-U) = t := by rw [he,exp_log ht']
  obtain ⟨hd',hu,hopt⟩ := hparams t ht htn hlog
  change 2 ≤ J at hj
  have hd : (J+log J)/2 ≤ d := le_max_right _ _
  have hd₀ : J/2 ≤ d := by linarith [log_nonneg (by linarith : 1 ≤ J)]
  refine le_trans (Nat.cast_le.mpr (f_le (r := 2*target d) ?_)) ?_
  · intro A hA ha
    obtain ⟨j,hj,hj',E,hE,hp,hm,hc,hlift,_⟩ := hlabels t ht htn d hd hu A hA ha
    obtain ⟨R,hR,hR',hRj⟩ : ∃ R : ℕ, target d ≤ R ∧ R ≤ 2*target d ∧ j*R = 2*target d := by
      rcases (by omega : j = 1 ∨ j = 2) with rfl|rfl
      · exact ⟨2*target d,by omega,le_rfl,one_mul _⟩
      · exact ⟨target d,le_rfl,by omega,rfl⟩
    rw [← hRj]
    let P := pairSupport n
    let low (i : Finset ℕ) := ((P i).filter (fun p : ℕ => exp (d+10000) < (p:ℝ))).card ≤ 2
    have hl : 0.505*L ≤ L-U := hlog.trans_eq he.symm
    by_cases h : (t:ℝ)/32 ≤ (E.filter low).card
    · obtain ⟨T,hts,htr,hc'⟩ := hsmall (E.filter low) P d R hd₀ hd'
        (le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr hl) (by norm_num)) (by rwa [he']))
        (fun i hi => hp i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2) hR hR'
      exact hlift R T (hts.trans (filter_subset _ _)) htr hc'
    have h' : exp (L-U)/32 ≤ (E.filter fun i => ¬low i).card := by
      have hh := card_filter_add_card_filter_not (s := E) low
      have hh' := congrArg (Nat.cast : ℕ → ℝ) hh
      rw [Nat.cast_add] at hh'
      rw [he']
      linarith
    obtain ⟨T,hts,htr,hc'⟩ := hlarge (E.filter fun i => ¬low i) P d U R hd₀ hd' hu hopt hl h'
      (fun i hi => hp i (mem_filter.mp hi).1) (fun i hi => hm i (mem_filter.mp hi).1)
      (fun i hi => hc i (mem_filter.mp hi).1)
      (fun _ hi => Nat.lt_of_not_ge (mem_filter.mp hi).2) hR hR'
    exact hlift R T (hts.trans (filter_subset _ _)) htr hc'
  · push_cast
    exact (target_bounds (by linarith : 1 ≤ d)).2.1

end KiwiLean.P16a
