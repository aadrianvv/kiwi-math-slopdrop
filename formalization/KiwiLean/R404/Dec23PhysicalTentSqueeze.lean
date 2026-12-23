import KiwiLean.R404.Dec23ContinuousTentAverage
/-! Genuine physical first-difference control for the two-sided
continuous tent readout at every compact tilt. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology BigOperators Classical

def tentPacket (n w:ℕ)(p:Icc (0:ℝ) 1):ℝ:=
  ∑i∈range w,(tentSlope w i*fullVolumeMass p (n+i+1)+(1-tentSlope w i)*fullVolumeMass p (n+w+i+1))

theorem tentAverage_eq_packet (n w:ℕ)(p:Icc (0:ℝ) 1):
    tentAverage (fun k=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass p k) n w=(n:ℝ)^(96/91:ℝ)*tentPacket n w p/(w:ℝ):=by
  unfold tentAverage tentPacket
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physical_tent_error {Λ:ℝ}(upper:UniformLocalUpper Λ 1 1):
    ∃B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1, |leadingArgument n p|≤Λ → ∀w:ℕ,0<w →
      |(n:ℝ)^(96/91:ℝ)*tentPacket n w p/(w:ℝ)-leadingAtom n p|≤B*((2*w+1:ℕ):ℝ)/(n:ℝ):=by
  obtain ⟨B,hB,H⟩:=leading_band_error_uniform upper
  refine ⟨B,hB,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n localBound pos p near w wp
  rw [←tentAverage_eq_packet]
  apply tentAverage_error _ n w wp
  intro m nm mw
  let i:=m-n
  have K:n+i=m:=by dsimp only [i];omega
  have one:leadingBand n i 1 p=(n:ℝ)^(96/91:ℝ)*fullVolumeMass p m:=by
    simp [leadingBand,exact_cardinal_interval_sum,K]
  have C:=localBound p near i 1 (by decide)
  rw [one] at C
  have le:i+1≤2*w+1:=by dsimp only [i];omega
  exact C.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hB) (Nat.cast_nonneg _))

#print axioms tentAverage_eq_packet
#print axioms physical_tent_error
end KiwiLean.R404.Triangular.RecordCross
end
