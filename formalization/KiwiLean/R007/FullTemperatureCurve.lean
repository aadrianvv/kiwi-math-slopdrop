import KiwiLean.R007.GaussianCurveEnvelope
import KiwiLean.R007.PhysicalCellScale
import KiwiLean.R007.WholeDyadicAddresses
/-! Correct the *true* thermal Gaussian amplitude at every integer cut
by a single packet envelope, with the right-edge gain L/M. No union over
test scales is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set ProbabilityTheory KiwiLean.R007.BlockFourier KiwiLean.R007.Moments

theorem curve_before_packet {n L k:ℕ}(lp:0<L)(kl:k≤L)(δ:ℕ→ℝ)(x:Fin n→ℝ):
    thresholdCurve L δ x k=((k:ℝ)/L)*thresholdCurve L δ x L:=by
  simp only [thresholdCurve,linearCellTotal,mul_sum]
  apply sum_congr rfl;intro i _
  have P:0<(L:ℝ):=by exact_mod_cast lp
  have b:0<((L+i.val:ℕ):ℝ):=by exact_mod_cast (show 0<L+i.val by omega)
  have f:(k:ℝ)/((L+i.val:ℕ):ℝ)≤1:=(div_le_one b).mpr (by exact_mod_cast (show k≤L+i.val by omega))
  have g:(L:ℝ)/((L+i.val:ℕ):ℝ)≤1:=(div_le_one b).mpr (by exact_mod_cast (Nat.le_add_right L i.val))
  rw [rowWeight,rowWeight,min_eq_right f,min_eq_right g]
  field_simp [P.ne',b.ne']

theorem all_temperature_curve (L n p:ℕ)(lp:0<L)(width:n≤L){M:ℝ}(mp:0<M)
    (endcut:((L+n-1:ℕ):ℝ)≤M):
    let δ:=fun i:ℕ=>cellSD (((L+i:ℕ):ℝ)/M)-1
    let G:=normalCells (fun _=>1) n
    ∃E:(Fin n→ℝ)→ℝ, Measurable E ∧ (∀x,0≤E x) ∧
      (∀x,∀k:ℕ,abs (thresholdCurve L δ x k)≤min 1 ((k:ℝ)/L)*E x) ∧
      Integrable (fun x=>(E x)^p) G ∧ (∫x,(E x)^p ∂G)≤
        (2:ℝ)^p*(1+2^p)*((2*(L:ℝ)/M*Real.sqrt (n:ℝ))^p*normalMoment p):=by
  intro δ G
  have lr:0<(L:ℝ):=by exact_mod_cast lp
  have ratio:(L:ℝ)/L=1:=div_self lr.ne'
  have dt(i:ℕ)(hi:i∈range n):abs (δ i)≤2*(L:ℝ)/M:=by
    have h:0<(((L+i:ℕ):ℝ)/M):=div_pos (by exact_mod_cast (show 0<L+i by omega)) mp
    have z:=mem_range.mp hi
    have b:((L+i:ℕ):ℝ)≤M:=(show ((L+i:ℕ):ℝ)≤(L+n-1:ℕ) by exact_mod_cast (show L+i≤L+n-1 by omega)).trans endcut
    exact (cell_sd_cost h ((div_le_one mp).mpr b)).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (show L+i≤2*L by omega)) mp.le)
  obtain ⟨E,me,ep,all,integr,lim⟩:=dyadic_curve_envelope n L L p lp lp width δ (by positivity : 0≤2*(L:ℝ)/M) dt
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
#print axioms all_temperature_curve
end KiwiLean.R007.BlockApprox
