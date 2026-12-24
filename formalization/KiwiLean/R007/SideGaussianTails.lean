import KiwiLean.R007.SideLowerEnvelope
import KiwiLean.R007.GeometricSide
/-! Genuine finite-scale Gaussian tails about the Durfee-side mode, for
the untruncated Boltzmann distribution. No central limit theorem is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory Set
open scoped ENNReal
def sideLaw (q:Tilt):Measure ℕ := (boltzLaw q).map DurfeeCode.d
private theorem dMeas : Measurable DurfeeCode.d := fun _ _=>MeasurableSet.of_discrete
instance (q:Tilt):IsProbabilityMeasure (sideLaw q) where
  measure_univ := by rw [sideLaw,Measure.map_apply dMeas MeasurableSet.univ]; simp
theorem sideLaw_atom (q:Tilt)(d:ℕ):(sideLaw q).real {d}=sideWeight q d/normalizer q := by
  rw [measureReal_def,sideLaw,Measure.map_apply dMeas (measurableSet_singleton d)]
  change ((boltzLaw q) {u | u.d=d}).toReal=_
  rw [boltz_side,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (normalizer_pos _).le,
    ENNReal.toReal_ofReal (sideWeight_pos _ _).le,div_eq_mul_inv,mul_comm]
private theorem from_envelope (q:Tilt)(d k:ℕ)
    (H:sideWeight q d≤sideWeight q (sideMode q)*(q:ℝ)^k):
    sideLaw q {d} ≤ (ENNReal.ofReal (q:ℝ))^k := by
  have P:(sideLaw q).real {sideMode q}≤1:=measureReal_le_one
  rw [sideLaw_atom,div_le_one (normalizer_pos _)] at P
  have E:(sideLaw q).real {d}≤(q:ℝ)^k := by
    rw [sideLaw_atom,div_le_iff₀ (normalizer_pos _),mul_comm]
    exact H.trans (mul_le_mul_of_nonneg_right P (pow_nonneg q.property.1.le _))
  simpa only [ofReal_measureReal (μ:=sideLaw q) (s:={d}) (measure_ne_top _ _),ENNReal.ofReal_pow q.property.1.le] using ENNReal.ofReal_le_ofReal E
private theorem tailPower (L j:ℕ):L*(L-1)+L*j ≤ (L+j)*(L+j-1) := by
  by_cases e:j=0
  · simp [e]
  have A:=Nat.mul_le_mul_left L (show L-1≤L+j-1 by omega)
  have B:=Nat.mul_le_mul_left j (show L≤L+j-1 by omega)
  rw [Nat.mul_comm j L] at B
  rw [Nat.add_mul]
  exact Nat.add_le_add A B
theorem side_tail_bound (q:Tilt)(L:ℕ):
    sideLaw q {n | sideMode q+L≤n ∨ n+L≤sideMode q} ≤
      2*(ENNReal.ofReal (q:ℝ))^(L*(L-1))/(1-(ENNReal.ofReal (q:ℝ))^L) := by
  let m:=sideMode q
  let r:=ENNReal.ofReal (q:ℝ)
  let F (j:ℕ):Set ℕ := {m+(L+j)} ∪ (if L+j≤m then {m-(L+j)} else ∅)
  have cover:{n:ℕ | m+L≤n ∨ n+L≤m} ⊆ ⋃j,F j := by
    rintro n (h|h)
    · apply Set.mem_iUnion.mpr
      refine ⟨n-(m+L),Or.inl ?_⟩
      change n=m+(L+(n-(m+L))); omega
    · apply Set.mem_iUnion.mpr
      refine ⟨m-(n+L),Or.inr ?_⟩
      rw [ite_eq_left (show L+(m-(n+L))≤m by omega)]
      change n=m-(L+(m-(n+L))); omega
  have r1:r≤1:=by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal q.property.2.le
  have term (j:ℕ):sideLaw q (F j)≤(2*r^(L*(L-1)))*(r^L)^j := by
    let u:=L+j
    have right:=from_envelope q (m+u) _ (upper_side_envelope q u)
    have left:sideLaw q (if u≤m then {m-u} else ∅) ≤ r^(u*(u-1)) := by
      split_ifs with h
      · exact from_envelope q _ _ (lower_side_envelope q u h)
      · simp
    have K:r^(u*(u-1))≤r^(L*(L-1))*(r^L)^j := by
      rw [←pow_mul,←pow_add]
      exact pow_le_pow_of_le_one (show 0≤r from bot_le) r1 (tailPower L j)
    calc sideLaw q (F j) ≤ sideLaw q {m+u} + sideLaw q (if u≤m then {m-u} else ∅) := measure_union_le _ _
         _ ≤ r^(u*(u-1))+r^(u*(u-1)) := add_le_add right left
         _ ≤ r^(L*(L-1))*(r^L)^j+r^(L*(L-1))*(r^L)^j := add_le_add K K
         _ = _ := by rw [←two_mul,mul_assoc]
  calc _ ≤ sideLaw q (⋃j,F j) := measure_mono cover
       _ ≤ ∑'j,sideLaw q (F j) := measure_iUnion_le _
       _ ≤ ∑'j,(2*r^(L*(L-1)))*(r^L)^j := ENNReal.tsum_le_tsum term
       _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,div_eq_mul_inv]
#print axioms sideLaw_atom
#print axioms side_tail_bound
end KiwiLean.R007