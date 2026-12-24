import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.Dec23CriticalCardinalFloor
import KiwiLean.R404.Dec23CriticalLocalUpper

/-! No assumption or claim of convergence of either normalized mass. The two
sharp powers are for the literal lattice atom and the full *finite* tail, not
a mass in an averaged window and not a continuum limiting measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Real KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_atom_and_finite_tail_powers_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ a A b B:ℝ,0<a ∧ 0<A ∧ 0<b ∧ 0<B ∧ ∀ᶠ n:ℕ in atTop,
      a*(n:ℝ)^(-(96/91:ℝ))≤fullVolumeMass critical n ∧
      fullVolumeMass critical n≤A*(n:ℝ)^(-(96/91:ℝ)) ∧
      b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)) := by
  obtain ⟨a,ap,lo⟩:=critical_cardinality_pointwise_floor_from_disk hc lim
  obtain ⟨A,A0,hi⟩:=critical_local_difference_upper_from_disk hc lim 0
  have exp:1+(5/91:ℝ)=96/91:=by norm_num
  have scaled:∀ᶠ n:ℕ in atTop,a≤(n:ℝ)^(1+(5/91:ℝ))*fullVolumeMass critical n ∧
      (n:ℝ)^(1+(5/91:ℝ))*fullVolumeMass critical n≤A:=by
    filter_upwards [lo,hi,eventually_gt_atTop (0:ℕ)] with n L U np
    have mp:0≤fullVolumeMass critical n:=measureReal_nonneg
    have powp:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) (96/91:ℝ)
    rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv] at L
    constructor
    · rw [exp,mul_comm]
      exact (div_le_iff₀ powp).mp L
    · simpa only [Nat.cast_zero,add_zero,diff,abs_of_nonneg mp] using U
  obtain ⟨b,B,bp,Bp,T⟩:=finiteClusterVolumeTail_bounds_of_scaled_mass critical (by norm_num:(0:ℝ)<5/91) ap A0 scaled
  refine ⟨a,A+1,b,B,ap,by linarith only [A0],bp,Bp,?_⟩
  filter_upwards [lo,scaled,T,eventually_gt_atTop (0:ℕ)] with n hn hh ht np
  refine ⟨hn,?_,ht⟩
  rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _),mul_comm,←exp]
  exact hh.2.trans (by linarith)

#print axioms critical_atom_and_finite_tail_powers_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
