import KiwiLean.R033.SignedLaplaceLimitContact
import KiwiLean.R033.InitialPairMixing

/-! Continuity of the zero test restricted to the actual right edge
of the reference window. The untested extension below frequency one
is deliberately excluded. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def zeroTerminalBand (J : ℝ) := terminalTest 1 (exp J) 0

theorem fresh_zero_terminal (F : FBM.{0} (1/2)) {J : ℝ} (jp : 0 ≤ J) (y : C(ℝ,ℝ)) :
    F.μ {z | freshSigned F z + y ∈ frontier (zeroTerminalBand J)} = 0 := by
  let T := Icc 1 (exp J)
  let _ : Nonempty T := ⟨⟨1,le_rfl,one_le_exp_iff.mpr jp⟩⟩
  let t := fun i : ℕ => (denseSeq T i : ℝ)
  let v := fun i : ℕ => (false,t i)
  have loc (i) : (v i).2 ∈ Icc 0 (exp J) :=
    ⟨zero_le_one.trans (denseSeq T i).2.1,(denseSeq T i).2.2⟩
  let a : ℝ := 1/2
  have ap : 0 ≤ a := by norm_num [a]
  have lt : a < 1 := by norm_num [a]
  let X := fun i : ℕ => unitRightRead F lt.le 2 (v i)
  have G : IsGaussianProcess X F.μ :=
    (smoothBrown_gaussian F lt.le).comp_right (fun i => rightLoad false (t i) 1 2)
  have m (i) : Measurable (X i) := smoothBrown_meas F lt.le _
  have cen (i) : (∫ z, X i z ∂F.μ) = 0 := smoothBrown_centered F lt _
  obtain ⟨c,hc⟩ := (isCompact_Icc.image y.continuous : IsCompact (y '' T)).bddAbove
  obtain ⟨p,pp,_,floor⟩ := unit_right_floor F (exp_pos J).le (le_max_left 0 (1+c))
  have pf : 0 < F.μ.real {z | ∀ i, X i z ≤ -y (t i) - 1} := by
    refine pp.trans_le ((floor ap le_rfl (by norm_num : (1:ℝ) ≤ 2) (by norm_num) v loc).trans
      (measureReal_mono ?_))
    intro z hz i
    have high : y (t i) ≤ c := hc ⟨t i,(denseSeq T i).2,rfl⟩
    exact (hz i).trans (by linarith only [high,le_max_right 0 (1+c)])
  apply measure_mono_null _ (gaussian_curve_null G m cen (fun i => -y (t i)) pf)
  intro z hz
  have E (i) : X i z = freshSigned F z (t i) := ((firstUnit_read F z).2 _).symm
  have closed : IsClosed (zeroTerminalBand J) := by
    simp only [zeroTerminalBand,terminalTest,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have pass : freshSigned F z + y ∈ zeroTerminalBand J := closed.closure_eq ▸ hz.1
  constructor
  · intro i
    rw [E,le_neg_iff_add_nonpos_right]
    exact pass _ (denseSeq T i).2
  intro n strict
  have inside : {v : C(ℝ,ℝ) | MapsTo v T (Iio 0)} ⊆ zeroTerminalBand J :=
    fun _ h _ hw => (h hw).le
  apply hz.2
  apply interior_maximal inside (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio)
  intro w hw
  have gap : freshSigned F z w ≤ -y w - 1/((n:ℝ)+1) := by
    apply (denseRange_denseSeq T).induction_on
      (p:=fun x => freshSigned F z x ≤ -y x - 1/((n:ℝ)+1)) ⟨w,hw⟩
      (isClosed_le ((freshSigned F z).continuous.comp continuous_subtype_val)
        ((y.continuous.comp continuous_subtype_val).neg.sub continuous_const))
    intro i
    exact (E i).symm.trans_le (strict i)
  change freshSigned F z w + y w < 0
  linarith only [gap,show 0 < 1/((n:ℝ)+1) by positivity]

#print axioms fresh_zero_terminal
end KiwiLean.R033
