import KiwiLean.R007.FullTemperatureCurve
import KiwiLean.R007.EndpointNoiseRotation
/-! Honest arbitrary-amplitude cell correction, needed twice for the
internal macro endpoint rotation. For the actual thermal/reference and
fresh/terminal channels the same upper scale 4L/m is uniform in all
temperatures and never costs the number of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set ProbabilityTheory KiwiLean.R007.BlockFourier KiwiLean.R007.Moments KiwiLean.R007.Gaussian

theorem all_discrepancy_curve (L n p:ℕ)(lp:0<L)(width:n≤L)(δ:ℕ→ℝ)
    {ε:ℝ}(ep₀:0≤ε)(dt:∀i∈range n,abs (δ i)≤ε):
    let G:=normalCells (fun _=>1) n
    ∃E:(Fin n→ℝ)→ℝ, Measurable E ∧ (∀x,0≤E x) ∧
      (∀x,∀k:ℕ,abs (thresholdCurve L δ x k)≤min 1 ((k:ℝ)/L)*E x) ∧
      Integrable (fun x=>(E x)^p) G ∧ (∫x,(E x)^p ∂G)≤
        (2:ℝ)^p*(1+2^p)*((ε*Real.sqrt (n:ℝ))^p*normalMoment p):=by
  intro G
  have lr:0<(L:ℝ):=by exact_mod_cast lp
  have ratio:(L:ℝ)/L=1:=div_self lr.ne'
  obtain ⟨E,me,ep,all,integr,lim⟩:=dyadic_curve_envelope n L L p lp lp width δ ep₀ dt
  refine ⟨E,me,ep,?_,integr,?_⟩
  · intro x k
    by_cases small:k≤L
    · have h:((k:ℝ)/L)≤1:=(div_le_one lr).mpr (by exact_mod_cast small)
      rw [curve_before_packet lp small,min_eq_right h,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤k/L)]
      exact mul_le_mul_of_nonneg_left (all x L le_rfl (by omega)) (by positivity)
    · have h:1≤((k:ℝ)/L):=(one_le_div lr).mpr (by exact_mod_cast (show L≤k by omega))
      rw [min_eq_left h,one_mul]
      by_cases last:k≤2*L
      · exact all x k (by omega) last
      · rw [threshold_constant_after L lp δ x k (by omega),←threshold_constant_after L lp δ x (2*L) (by omega)]
        exact all x (2*L) (by omega) le_rfl
  · simpa only [ratio,min_self,one_mul] using lim

theorem rotated_coefficient_envelopes {m L n:ℕ}(lp:0<L)(hm:0<m)(nl:n≤L)
    (endcut:L+n-1≤m){M:ℝ}(mm:(m:ℝ)≤M)(i:ℕ)(hi:i∈range n):
    let h:=((L+i:ℕ):ℝ)/M
    let b:=reserveGain m (L+i)
    abs (cellSD h*keepGain b-1)≤4*(L:ℝ)/m ∧ abs (cellSD h*b)≤4*(L:ℝ)/m:=by
  intro h b
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have xp:0<M:=mp.trans_le mm
  have il:=mem_range.mp hi
  have j:L+i≤m:=by omega
  have jl:L+i≤2*L:=by omega
  have pos:0<((L+i:ℕ):ℝ):=by exact_mod_cast (show 0<L+i by omega)
  have h0:0<h:=div_pos pos xp
  have h1:h≤1:=(div_le_one xp).2 ((show ((L+i:ℕ):ℝ)≤m by exact_mod_cast j).trans mm)
  have H:h≤(2*(L:ℝ))/m:=(div_le_div_of_nonneg_left pos.le mp mm).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast jl) mp.le)
  obtain ⟨b0,br,b1⟩:=reserve_channel_size j
  have B:b≤(2*(L:ℝ))/m:=br.trans ((div_le_div_of_nonneg_left pos.le mp (by linarith)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast jl) mp.le))
  obtain ⟨u,v⟩:=thermal_rotate_cost h0 h1 b0 b1
  change abs (cellSD h*keepGain b-1)≤h+b at u
  change abs (cellSD h*b)≤2*b at v
  exact ⟨u.trans ((add_le_add H B).trans_eq (by ring)),
    v.trans ((mul_le_mul_of_nonneg_left B (by norm_num:0≤(2:ℝ))).trans_eq (by ring))⟩
#print axioms all_discrepancy_curve
#print axioms rotated_coefficient_envelopes
end KiwiLean.R007.BlockApprox
