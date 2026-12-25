import KiwiLean.R007.TwoWingCutCensus
import KiwiLean.R007.SignedPhysicalWingGap
import KiwiLean.R007.OrdinaryActualEscape
/-! Genuine integer gaps plateau, as do the thermal *step* sums; the
continuum comparison need not plateau. This extension supplies exactly
the extra last endpoint to interpolate across the final physical cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.Switch.Low
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch

theorem last_white_gap (m:ℕ)(v w:Fin m→ℝ):
    whiteGap v w (m+1)=whiteGap v w m:=by
  unfold whiteGap
  apply sum_congr rfl;intro i _
  have P:0<(i.val:ℝ)+1:=by positivity
  have K:(i.val:ℝ)+1≤m:=by exact_mod_cast i.isLt
  have K':(i.val:ℝ)+1≤(m+1:ℕ):=K.trans (by exact_mod_cast Nat.le_succ m)
  simp only [cutW,min_eq_left ((one_le_div P).mpr K),min_eq_left ((one_le_div P).mpr K')]

theorem last_discrete_gap (m:ℕ)(M:ℝ)(v:ArrayPair m):lowGap M v (m+1)=lowGap M v m:=by
  unfold lowGap
  rw [last_capped_gap,last_capped_gap]

theorem last_plateau_bad_subset {Ω:Type*}{m:ℕ}(hm:0<m)(E:ℕ→Ω→ℝ)(K:ℕ→ℝ)
    (last:∀z,E (m+1) z=E m z):
    {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ K (min k m)<abs (E k z)/sqrt k}⊆
      {z|∃k:ℕ,0<k ∧ k≤m ∧ K k<abs (E k z)/sqrt k}:=by
  rintro z ⟨k,pos,bound,fail⟩
  by_cases inside:k≤m
  · rw [min_eq_left inside] at fail;exact ⟨k,pos,inside,fail⟩
  · have eq:k=m+1:=by omega
    subst k;rw [min_eq_right (Nat.le_succ m),last] at fail
    refine ⟨m,hm,le_rfl,fail.trans_le ?_⟩
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos.mpr (by exact_mod_cast hm))
      (sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))

theorem gibbs_bad_at_last {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(hm:0<m)(M:ℝ)(counts:Ω→ArrayPair m)(g h:Ω→Fin m→ℝ)(K:ℕ→ℝ):
    ν.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ K (min k m)<abs (lowGap M (counts z) k-whiteGap (g z) (h z) k)/sqrt k}
      ≤ν.real {z|∃k:ℕ,0<k ∧ k≤m ∧ K k<abs (lowGap M (counts z) k-whiteGap (g z) (h z) k)/sqrt k}:=by
  apply measureReal_mono _ (measure_ne_top ν _)
  apply last_plateau_bad_subset hm
  intro z;rw [last_discrete_gap,last_white_gap]
#print axioms gibbs_bad_at_last
end KiwiLean.R007.BlockApprox

