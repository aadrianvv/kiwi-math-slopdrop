import KiwiLean.R007.ExactEndpointGluing
import KiwiLean.R007.ExactWindowMark
/-! Full zero-barrier survival has the same *order* as the central
integer-cut event when a fixed early cap and a fixed-fraction terminal
cap are discarded. The constants are independent of temperature and
side. Moreover the last cut still has a positive CLT-scale reserve.
No stationary or continuous probability appears in this lower bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier Middle
open scoped ENNReal NNReal Classical Topology

def markFee := exp (-fee 1)/4
theorem markFee_pos : 0<markFee := by unfold markFee;positivity

theorem true_mark_cut {M:ℝ} (p:0<M) {d m:ℕ} (hm:0<m) (fit:ceiling 1≤√(m:ℝ))
    (inside:m+m≤d) (temp:2*(m:ℝ)≤M) :
    markFee ≤ (pairLaw (boltzTilt M p) d).real (mark d (m+m) (M*√((m+m:ℕ):ℝ))) := by
  obtain ⟨w,hw⟩:=Nat.exists_eq_add_of_le inside
  subst d
  apply (window_mark_price p m w (m+m) hm (by omega) temp (a:=1) zero_le_one fit).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  change M*√((m+m:ℕ):ℝ) ≤ raw v (m+m)
  change 2*(1*√(m:ℝ)) ≤ raw v (m+m)/M at hv
  have sq : √((m+m:ℕ):ℝ)≤2*√(m:ℝ) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact (mul_le_mul_of_nonneg_left sq p.le).trans (by
    linarith only [(le_div_iff₀ p).mp hv])

theorem central_to_all_lower {M:ℝ} (p:0<M) {d P Q:ℕ} (pp:0<P) (ord:P≤Q)
    (fit:ceiling 1≤√(P:ℝ)) (last:Q+Q≤d) (temp:2*(Q:ℝ)≤M)
    {A:ℝ} (pa:0<A) (cover:√(d:ℝ)≤A*√((Q+Q:ℕ):ℝ))
    (big: 2*√((P+P:ℕ):ℝ)≤M) (big':4≤M*√((Q+Q:ℕ):ℝ)) :
    let μ:=pairLaw (boltzTilt M p) d
    let K:=P+P
    let H:=Q+Q
    μ.real (centralCuts d K H) * (markFee^2/(51200*A*(K:ℝ))) ≤
      μ.real (bare d (M*√(H:ℝ)/2)) := by
  intro μ K H
  have k : 0<K := by omega
  have kh : K≤H := by dsimp [K,H];omega
  have hd : 0<d:=k.trans_le (kh.trans last)
  have rK:0<√(K:ℝ):=by positivity
  have hiH:0<H:=k.trans_le kh
  have rH:0<√(H:ℝ):=by positivity
  have rd:0<√(d:ℝ):=by positivity
  have pK:0<(K:ℝ):=by exact_mod_cast k
  let x:=M/√(K:ℝ)
  let y:=M*√(H:ℝ)/2
  have hx:2≤x:=(le_div_iff₀ rK).mpr big
  have hy:2≤y:=by dsimp [y];linarith only [big']
  have bx:x≤M*√(K:ℝ):=by
    apply (div_le_iff₀ rK).mpr
    rw [mul_assoc,←sq,sq_sqrt pK.le]
    exact le_mul_of_one_le_right p.le (by exact_mod_cast k)
  have by':y≤M*√(d:ℝ):=by
    have H0:=mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast last : (H:ℝ)≤d)) p.le
    dsimp [y];linarith only [H0,mul_pos p rH]
  have e:=finite_end_price p k kh last x y hx hy bx by'
  have f1 : markFee≤μ.real (mark d K (x*K)) := by
    have hxK:x*(K:ℝ)=M*√(K:ℝ):=by unfold x;field_simp;rw[sq_sqrt pK.le]
    rw [hxK]
    exact true_mark_cut p pp fit (kh.trans last) ((by exact_mod_cast Nat.mul_le_mul_left 2 ord : 2*(P:ℝ)≤2*(Q:ℝ)).trans temp)
  have f2 : markFee≤μ.real (mark d H (2*y)) := by
    rw [show 2*y=M*√(H:ℝ) by dsimp[y];ring]
    exact true_mark_cut p (pp.trans_le ord) (fit.trans (sqrt_le_sqrt (by exact_mod_cast ord))) last temp
  have l1 : x/(160*(M*√(K:ℝ))) = 1/(160*(K:ℝ)) := by
    dsimp [x];field_simp; nlinarith only [sq_sqrt pK.le]
  have l2 : 1/(320*A)≤ y/(160*(M*√(d:ℝ))) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_left cover p.le]
  apply le_trans _ e
  rw [l1]
  calc
    _ = (μ.real (centralCuts d K H)*markFee*markFee)*(1/(160*(K:ℝ)))*(1/(320*A)) :=by ring
    _ ≤ _ :=by gcongr; exact markFee_pos.le

#print axioms true_mark_cut
#print axioms central_to_all_lower
end KiwiLean.R007.Switch.Low.Sharp

