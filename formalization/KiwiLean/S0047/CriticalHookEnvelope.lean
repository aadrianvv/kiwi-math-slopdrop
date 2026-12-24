import KiwiLean.S0047.CriticalHookTrueBudget

/-! A stronger uniform envelope for the critical signed trace. Any family of
nonnegative coefficients bounded by the ordinary Specht degrees fits in the
same factorial gap. This also applies to the actual tableau LR weights. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def dimensionEnvelope (m r:ℕ) : ℕ := (∑b:Nat.Partition r,spechtDim b)*Fintype.card (SelfAt m r)
def wholeEnvelope (m:ℕ) : ℕ := ∑r:Fin m,dimensionEnvelope m r

theorem whole_envelope_quartic {m:ℕ} (hm:1≤m) :
  (wholeEnvelope m)^4≤2^(7*m)*((m-1).factorial)^2 := by
  let h:=Nat.sqrt (2^(m-1)*(m-1).factorial)
  apply quartic_trace_reduction (h:=h) hm _ (Nat.sqrt_le' _)
  calc
    _≤∑r:Fin m,h*Fintype.card (SelfAt m r):=Finset.sum_le_sum (fun r _=>Nat.mul_le_mul_right _ (dim_global r.isLt))
    _=_:=by rw [←Finset.mul_sum,layer_card_mass,Nat.mul_comm]

theorem whole_envelope_gap {m:ℕ} (hm:8≤m) : 2*wholeEnvelope m<m.factorial := by
  by_cases sm:m≤27
  · exact finite_second_moment_gap hm sm (fun _=>spechtDim) (fun r _=>(actual_dimension_squares r).le)
  · have hh:=whole_envelope_quartic (show 1≤m by omega)
    have big:=large_margin m (by omega)
    by_contra! contra
    have low:=Nat.pow_le_pow_left contra 4
    have high:16*(wholeEnvelope m)^4<m.factorial^4:=calc
      _≤16*(2^(7*m)*((m-1).factorial)^2):=Nat.mul_le_mul_left 16 hh
      _=2^(7*m+4)*((m-1).factorial)^2:=by rw [pow_add];ring
      _< _ := big
    rw [mul_pow] at low;norm_num at low;omega

#print axioms whole_envelope_gap
end
end KiwiLean.S0047.CriticalHook
