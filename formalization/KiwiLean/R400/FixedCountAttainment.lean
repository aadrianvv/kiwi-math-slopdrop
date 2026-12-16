import KiwiLean.R400.FixedCountFactorLimit
import KiwiLean.R400.FixedAttainedMarkScaling
import KiwiLean.R400.FixedSchifferActualFeasibility
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The normalized distinct infimum is actually attained by coincident 1-points

Take the infimum among the genuine distinct simple marked candidates.
The actual holomorphic subsequence carries the marks and their
analytic units to the limit, so no marks disappear. A positive optimum
follows from the different prescribed values. If the two 1-points
were still distinct, rescaling that optimum would give precisely the
actual normalized no-better minimizer excluded by the Schiffer proof.
The external collision comparison with the sharp BE parameter is not
part of this theorem.
-/

namespace KiwiLean.R400.FixedCountAttainment

open Complex Set Metric Filter
open scoped Topology
open FixedMarkedFactorization FixedCountFactorLimit FixedAttainedMarkScaling
open FixedSchifferActualFeasibility FixedLocallyUnivalentMinimizer

noncomputable section

def markMax (a b c : ℂ) : ℝ := max ‖a‖ (max ‖b‖ ‖c‖)

def distinctMarkRadii (R : ℝ) : Set ℝ :=
  {r | ∃ (f : ℂ→ℂ) (a b c : ℂ), MarkedData R f a b c ∧ r=markMax a b c}

private theorem markMax_bounds {a b c : ℂ} {m : ℝ} (h : markMax a b c=m) :
    ‖a‖≤m ∧ ‖b‖≤m ∧ ‖c‖≤m := by
  rw [← h]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem actual_distinct_infimum_attained_at_collision {R : ℝ}
    (large : 39<R) (seed : (distinctMarkRadii R).Nonempty) :
    ∃ (g U V : ℂ→ℂ) (a b : ℂ),
      0<sInf (distinctMarkRadii R) ∧ markMax a b b=sInf (distinctMarkRadii R) ∧
      ‖a‖≤1 ∧ ‖b‖≤1 ∧ a≠b ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) R) ∧
      SeparatedFactors R g a b b U V := by
  let S := distinctMarkRadii R
  let β := sInf S
  have below : BddBelow S := by
    refine ⟨0,?_⟩
    rintro x ⟨f,a,b,c,h,rfl⟩
    exact (norm_nonneg _).trans (le_max_left _ _)
  have leOne : β≤1 := by
    obtain ⟨x,hx⟩ := seed
    have lower := csInf_le below hx
    obtain ⟨f,a,b,c,h,e⟩ := hx
    rw [e] at lower
    exact lower.trans (max_le h.markA (max_le h.markB h.markC))
  have prox (n : ℕ) :
      ∃ (f : ℂ→ℂ) (a b c : ℂ), MarkedData R f a b c ∧
        β≤markMax a b c ∧ markMax a b c<β+1/((n:ℝ)+1) := by
    have p : β<β+1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt seed p
    have lower := csInf_le below hx
    obtain ⟨f,a,b,c,h,eq⟩ := hx
    rw [eq] at lower hlt
    exact ⟨f,a,b,c,h,lower,hlt⟩
  choose F a b c data hLow hUp using prox
  obtain ⟨s,g,U,V,a₀,b₀,c₀,sm,ha,hb,hc,na,nb,nc,analytic,factors⟩ :=
    exists_factor_limit_of_fixed_count_sequence large F a b c data
  have radii : Tendsto (fun n => markMax (a n) (b n) (c n)) atTop (nhds β) := by
    have zerolim : Tendsto (fun n : ℕ => markMax (a n) (b n) (c n)-β) atTop (nhds 0) :=
      squeeze_zero (fun n => sub_nonneg.mpr (hLow n))
        (fun n => by linarith [hUp n]) tendsto_one_div_add_atTop_nhds_zero_nat
    have t := zerolim.add (tendsto_const_nhds (x:=β))
    simpa only [sub_add_cancel,zero_add] using t
  have opt : markMax a₀ b₀ c₀=β :=
    tendsto_nhds_unique (ha.norm.max (hb.norm.max hc.norm)) (radii.comp sm.tendsto_atTop)
  have aIn : a₀∈ball (0:ℂ) R := mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have bIn : b₀∈ball (0:ℂ) R := mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have different : a₀≠b₀ := by
    intro e
    have az : g a₀=0 := by rw [factors.atZero a₀ aIn,sub_self,zero_mul]
    have bo : g b₀=1 := sub_eq_zero.mp (by rw [factors.atOne b₀ bIn,sub_self,zero_mul,zero_mul])
    rw [e,bo] at az
    exact one_ne_zero az
  obtain ⟨aβ,bβ,cβ⟩ := markMax_bounds opt
  have positive : 0<β := by
    by_contra! e
    have aZero : a₀=0 := norm_eq_zero.mp (le_antisymm (aβ.trans e) (norm_nonneg _))
    have bZero : b₀=0 := norm_eq_zero.mp (le_antisymm (bβ.trans e) (norm_nonneg _))
    exact different (aZero.trans bZero.symm)
  have collide : b₀=c₀ := by
    by_contra bc
    have limitData := factored_distinct_marked_data large analytic na nb nc factors bc
    have largeScale : 39<R/β := (lt_div_iff₀ positive).2 (by linarith [mul_le_mul_of_nonneg_left leOne (by norm_num : (0:ℝ)≤39)])
    have normData := scale_marked_domain positive largeScale limitData aβ bβ cβ
    have minimum : NoBetterCompetitor (R/β) := by
      intro h x y z hData hx hy hz
      let d := 1/β
      have dp : 0<d := one_div_pos.mpr positive
      have dOne : 1≤d := (le_div_iff₀ positive).2 (by simpa only [one_mul] using leOne)
      have back : (R/β)/d=R := by dsimp [d]; field_simp [positive.ne']
      have hback := scale_marked_domain dp (by rw [back]; exact large) hData
        (hData.markA.trans dOne) (hData.markB.trans dOne) (hData.markC.trans dOne)
      rw [back] at hback
      have seen : markMax (x/(d:ℂ)) (y/(d:ℂ)) (z/(d:ℂ))∈S :=
        ⟨_,_,_,_,hback,rfl⟩
      have smaller (w : ℂ) (wSmall : ‖w‖<1) : ‖w/(d:ℂ)‖<β := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
        apply (div_lt_iff₀ dp).2
        have eq : β*d=1 := by dsimp [d]; field_simp [positive.ne']
        rwa [eq]
      have tooSmall := max_lt (smaller x hx) (max_lt (smaller y hy) (smaller z hz))
      exact (not_lt_of_ge (csInf_le below seen)) tooSmall
    exact no_distinct_minimizer_actual_schiffer normData minimum
  subst c₀
  exact ⟨g,U,V,a₀,b₀,positive,opt,na,nb,different,analytic,factors⟩

end
end KiwiLean.R400.FixedCountAttainment
