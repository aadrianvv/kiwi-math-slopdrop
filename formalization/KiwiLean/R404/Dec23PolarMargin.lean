import KiwiLean.R404.Dec23ChartClosedHex
/-! Genuine reversed crossing order for two buffered perpendicular charts.
The charts themselves can be arbitrary plane homeomorphisms. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set Filter Real Metric GPSQuad
open scoped ENNReal Topology
variable {X:Type*} [TopologicalSpace X]

def polar (q:Quad X)(t:ℝ):Quad X:=perpendicular (padded q t)
theorem polar_ax (q:Quad X)(t:ℝ)(x:X):
    (polar q t).chart x=((q.chart x).2,(q.chart x).1-(q.left+q.right)/2):=by
  change (_, (q.chart x).1- ((q.left+margin q t)+(q.right-margin q t))/2)=_
  apply Prod.ext
  · rfl
  · dsimp;ring

theorem polar_box (q:Quad X)(t:ℝ)(x:X):x∈rectangle (polar q t) ↔
    -(q.halfWidth+margin q t)≤(q.chart x).2 ∧ (q.chart x).2≤q.halfWidth+margin q t ∧
    q.left+margin q t≤(q.chart x).1 ∧ (q.chart x).1≤q.right-margin q t:=by
  change ((polar q t).left≤((polar q t).chart x).1 ∧ _ ∧ _) ↔ _
  rw [polar_ax];change _ ∧ _ ∧ |(q.chart x).1-(q.left+q.right)/2|≤
    ((q.right-margin q t)-(q.left+margin q t))/2 ↔ _
  simp only [abs_le]
  constructor
  · rintro ⟨a,b,c,d⟩;exact ⟨a,b,by linarith only [c],by linarith only [d]⟩
  · rintro ⟨a,b,c,d⟩;exact ⟨a,b,by linarith only [c],by linarith only [d]⟩
theorem polar_side (q:Quad X)(t:ℝ)(b:Bool){x:X}(h:x∈side (polar q t) b):
    (q.chart x).2=(if b then q.halfWidth+margin q t else -(q.halfWidth+margin q t)):=by
  have H:=h.1
  rw [polar_ax] at H
  exact H

theorem margin_strict (q:Quad X){s t:ℝ}(s0:0≤s)(st:s<t)(t1:t≤1):margin q s<margin q t:=by
  simp only [margin,max_eq_right s0,max_eq_right (s0.trans st.le),min_eq_right (st.le.trans t1),min_eq_right t1]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right st (sub_pos.mpr q.left_lt_right)) (by norm_num)

theorem robust_polar_order (q:Quad X){s t:ℝ}(s0:0≤s)(st:s<t)(t1:t≤1):
    Robust (polar q s) (polar q t):=by
  have less:=margin_strict q s0 st t1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [polar_ax];change (q.chart x).2 < -(q.halfWidth+margin q s)
    have y:=polar_side q t false hx;change (q.chart x).2= -(q.halfWidth+margin q t) at y
    linarith only [y,less]
  · intro x hx
    rw [polar_ax];change q.halfWidth+margin q s < (q.chart x).2
    have y:=polar_side q t true hx;change (q.chart x).2=q.halfWidth+margin q t at y
    linarith only [y,less]
  · intro x hx
    rw [polar_ax];change |(q.chart x).1-(q.left+q.right)/2| <
      ((q.right-margin q s)-(q.left+margin q s))/2
    obtain ⟨_,_,a,b⟩:=(polar_box q t x).mp hx
    exact abs_lt.mpr ⟨by linarith only [a,less],by linarith only [b,less]⟩

theorem two_middle_quads [LocallyCompactSpace X]{p q:Quad X}(pq:Robust p q):
    ∃s t:ℝ,0<s ∧ s<t ∧ t≤1 ∧ Robust p (padded q t) ∧ Robust (polar q s) (polar q t):=by
  have T:Tendsto (fun n:ℕ=>(p,padded q (1/((n:ℝ)+1)))) atTop (𝓝 (p,q)):=by
    simpa only [padded_zero,Function.comp_apply] using tendsto_const_nhds.prodMk_nhds ((continuous_padded q).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,h⟩:=(T.eventually (open_robust.mem_nhds pq)).exists
  let t:=1/((n:ℝ)+1)
  have tp:0<t:=by dsimp only [t];positivity
  have t1:t≤1:=by dsimp only [t];apply (div_le_one (by positivity)).mpr;linarith only [Nat.cast_nonneg (α:=ℝ) n]
  exact ⟨t/2,t,half_pos tp,half_lt_self tp,t1,h,robust_polar_order q (half_pos tp).le (half_lt_self tp) t1⟩
#print axioms robust_polar_order
#print axioms two_middle_quads
end KiwiLean.R404.SquareDuality