import KiwiLean.S0047.CriticalHookLRStep
import KiwiLean.S0047.CriticalHookSlotCoefficients
import KiwiLean.S0047.CriticalHookWeighted
import KiwiLean.S0047.CriticalHookPieriActual

/-! The exact nonzero exchange ranks for the difficult hook: one never
identifies the LR coefficients with a postulated skew Specht decomposition.
The ordinary character, the combinatorial insertion, and the signed bound
meet at the same actual tableau coefficients. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungGraph
noncomputable section
open scoped Classical

def lrVector (m:ℕ) (y:YoungDiagram):Vec :=
  if h:y≤staircase m then coeffVec (lrWeight (⟨y,h,rfl⟩:Level m (deleted m y).card)) else 0
lemma lrVector_at {m r:ℕ} (p:Level m r) : lrVector m p.val=coeffVec (lrWeight p) :=by
  rcases p with ⟨p,h,e⟩;subst r;simp [lrVector,h]
lemma lr_local {m r:ℕ} (p:Level m r) (q:Level m (r+1)) (l:Link p q) : lrVector m q.val=U (lrVector m p.val) :=by
  rw [lrVector_at,lrVector_at];ext y;rw [coeff_up_at]
  by_cases deg:y.card=r+1
  · let γ:=y.toPartition deg;have eq:partitionDiagram γ=y:=YoungDiagram.ofPartition_toPartition deg
    rw [←eq,coeffVec_value];simpa only [mem_up,partitionDiagram_card,true_and,and_true] using lr_isolated_step p q l γ
  · rw [coeff_zero_wrong_degree _ deg];symm;apply Finset.sum_eq_zero;intro b _
    have nx:y∉upNeighbors (partitionDiagram b):=by rw [mem_up,partitionDiagram_card];simp [deg]
    simp [nx]

lemma lr_ordinary_adjacent {m r:ℕ} (hm:1≤m) (hr:r<m) :
  (∑a:Level m r,twist (lrVector m a.val) (lrVector m a.val))=
      ordinaryHook m r+(if r=0 then 0 else ordinaryHook m (r-1)) := by
  calc
    _ = Weighted.ordinary (lrWeight (m:=m) (r:=r)):=by
      apply Finset.sum_congr rfl;intro a _;rw [lrVector_at,twist_coeffVec]
    _ = _ :=by
      rw [←Weighted.plain _ (level_bound hm hr).le (literal_lr_restriction m r _),
        actual_hook_pieri hm r hr true,actual_hook_pieri hm r hr false]
      unfold ordinaryHook;split <;> omega

theorem lr_critical_floor {m:ℕ} (hm:8≤m) : m.factorial≤2*ordinaryHook m (m-1) := by
  have hm':1≤m:=by omega
  have z:(∑a:Level m 0,twist (lrVector m a.val) (lrVector m a.val))=ordinaryHook m 0:=by
    simpa using lr_ordinary_adjacent (r:=0) hm' (by omega)
  have loc:∀r,r+1<m→∀p:Level m r,∀q:Level m (r+1),Link p q→lrVector m q.val=U (lrVector m p.val):=fun _ _ p q l=>lr_local p q l
  apply hook_floor_concrete (by omega) (lrVector m) (ordinaryHook m)
  · rw [z,sign_hook_zero hm']
  · rw [z]
  · intro r hr;simpa using lr_ordinary_adjacent (r:=r+1) hm' hr
  · exact loc
  · intro r hr p;exact isolated_factor_from_edges (lrVector m) U loc r (by omega) p

theorem lr_critical_trace {m:ℕ} (hm:1≤m) : (hookRank m (m-1) true-hookRank m (m-1) false)+
    (hookRank m (m-1) false-hookRank m (m-1) true)≤wholeEnvelope m := by
  have bound:=alternate_telescope (k:=m) (hookDifference m) (fun r=>(dimensionEnvelope m r:ℝ))
    (fun r hr=>(difference_adjacent hr (actual_hook_pieri hm)) ▸
      Weighted.trace_envelope _ (level_bound hm hr).le (literal_lr_restriction m r _) (fun a b=>lrWeight_le a b))
    (m-1) (by omega)
  have e:m-1+1=m:=by omega
  rw [e,←Fin.sum_univ_eq_sum_range] at bound
  have res:‖hookDifference m (m-1)‖≤(wholeEnvelope m:ℝ):=by simpa [wholeEnvelope] using bound
  unfold hookDifference at res;rw [←nat_distance_norm] at res;exact_mod_cast res

theorem critical_hook_both {m:ℕ} (hm:8≤m) : 0<hookRank m (m-1) true ∧ 0<hookRank m (m-1) false := by
  have floor:=lr_critical_floor hm;unfold ordinaryHook at floor
  have trace:=lr_critical_trace (m:=m) (by omega);have gap:=whole_envelope_gap hm;omega

#print axioms critical_hook_both
end
end KiwiLean.S0047.CriticalHook
