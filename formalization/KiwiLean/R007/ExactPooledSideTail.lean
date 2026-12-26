import KiwiLean.R007.ExactMarkedSideMixture
import KiwiLean.R007.ExactDurfeeMacroTail
import KiwiLean.R007.OriginalSizePrice

/-! Side truncation of the true pooled numerator; removing a fixed
proportional neighborhood of the modal side costs exponentially little
even after application of any fixed polynomial normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

def twoMarked (q:Tilt)(n:ℕ)(J:Set ℕ):ℝ:=
  (boltzLaw q).real (markedSizeOn n J)+(boltzLaw q).real (markedSizeOn (n+1) J)

def twoAll (q:Tilt)(n:ℕ):ℝ:=
  (boltzLaw q).real (Switch.allCuts n (fun _=>0))+(boltzLaw q).real (Switch.allCuts (n+1) (fun _=>0))

theorem two_marked_exact {M:ℝ}(p:0<M)(n:ℕ)(J:Set ℕ):
    twoMarked (boltzTilt M p) n J=∑'d:ℕ,(sideLaw (boltzTilt M p)).real {d}*
          J.indicator (fun d=>jointAtom p d n+jointAtom p d (n+1)) d:=by
  classical
  let q:=boltzTilt M p
  let w:=fun d:ℕ=>(sideLaw q).real {d}
  have hw:Summable w:=by simp only[w,sideLaw_atom];exact (sideWeight_summable q).div_const _
  have bound (j:ℕ):Summable (fun d:ℕ=>w d*J.indicator (fun d=>jointAtom p d j) d):=by
    apply Summable.of_nonneg_of_le _ _ hw
    · intro d
      by_cases yes:d∈J
      · rw[indicator_of_mem yes];exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · simp [indicator_of_notMem yes]
    · intro d
      by_cases yes:d∈J
      · rw[indicator_of_mem yes];exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
      · simp only[indicator_of_notMem yes,mul_zero];exact measureReal_nonneg
  rw [twoMarked,marked_side_size_mixture,marked_side_size_mixture,←(bound n).tsum_add (bound (n+1))]
  apply tsum_congr;intro d
  by_cases yes:d∈J
  · simp only[indicator_of_mem yes,mul_add,w,q]
  · simp only[indicator_of_notMem yes,mul_zero,add_zero]

theorem two_all_split (q:Tilt)(n:ℕ)(J:Set ℕ):
   twoAll q n=twoMarked q n J+twoMarked q n Jᶜ:=by
  rw[twoAll,marked_all_split _ n J,marked_all_split _ (n+1) J,twoMarked,twoMarked]
  ring

theorem two_mark_negligible (ε:ℝ)(ep:0<ε)(θ:ℝ):
    Tendsto (fun n=>(temperature n)^θ*originalScale n*
        twoMarked (originalTilt n) n (offMacro ε (temperature n))) atTop (𝓝 0):=by
  have H:=(every_power_negligible temperature temperature_pos temperature_large ep (θ+3/2)).const_mul 2
  rw [mul_zero] at H
  have p(n:ℕ):0≤twoMarked (originalTilt n) n (offMacro ε (temperature n)):=add_nonneg measureReal_nonneg measureReal_nonneg
  apply squeeze_zero (fun n=>mul_nonneg (mul_nonneg (Real.rpow_nonneg (temperature_pos n).le _) (scale_pos_of_integer n).le) (p n)) _ H
  intro n
  let J:=offMacro ε (temperature n)
  have A:twoMarked (originalTilt n) n J≤2*(sideLaw (originalTilt n)).real J:=by
    unfold twoMarked
    linarith only [marked_side_tail_bound (originalTilt n) n J,marked_side_tail_bound (originalTilt n) (n+1) J]
  have ident:(temperature n)^θ*originalScale n=(temperature n)^(θ+3/2):=by
    unfold originalScale;rw [sqrt_eq_rpow,show θ+3/2=θ+1+1/2 by ring,Real.rpow_add (temperature_pos n),Real.rpow_add (temperature_pos n),Real.rpow_one];ring
  rw [ident]
  exact (mul_le_mul_of_nonneg_left A (Real.rpow_nonneg (temperature_pos n).le _)).trans_eq (by change _=2*((temperature n)^(θ+3/2)*(sideLaw (originalTilt n)).real J);ring)

#print axioms two_marked_exact
#print axioms two_mark_negligible
end KiwiLean.R007.BlockFourier.Temperature
