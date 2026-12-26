import KiwiLean.R033.PositiveWord
/-! The two-sign positivity margin persists on a real neighborhood
of the entire closed unit interval. The same finite word therefore
works with increasing and decreasing normalized exponential weights. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped Topology

theorem positive_near_unit (f:ℝ→ℝ) (cf:Continuous f) (pos:∀x,|x|≤1→0<f x):
    ∃δ κ:ℝ,0<δ ∧ 0<κ ∧ ∀x,|x|≤1+δ→κ≤f x:=by
  obtain ⟨c,hc,F⟩:=isCompact_Icc.exists_forall_le' (s:=Icc (-1:ℝ) 1) cf.continuousOn
    (fun x hx=>pos x (abs_le.mpr hx))
  let U: Set ℝ:={x|c/2<f x}
  have op:IsOpen U:=isOpen_lt continuous_const cf
  have lf:(-1:ℝ)∈U:=(half_lt_self hc).trans_le (F _ (by constructor <;>norm_num))
  have rt:(1:ℝ)∈U:=(half_lt_self hc).trans_le (F _ (by constructor <;>norm_num))
  obtain ⟨l,hl,L⟩:=Metric.isOpen_iff.mp op (-1) lf
  obtain ⟨r,hr,R⟩:=Metric.isOpen_iff.mp op 1 rt
  let δ:=min l r/2
  have dl:δ<l:=(half_lt_self (lt_min hl hr)).trans_le (min_le_left _ _)
  have dr:δ<r:=(half_lt_self (lt_min hl hr)).trans_le (min_le_right _ _)
  refine ⟨δ,c/2,half_pos (lt_min hl hr),half_pos hc,?_⟩
  intro x hx
  obtain ⟨lo,hi⟩:=abs_le.mp hx
  by_cases a:x< -1
  · have h:x∈Metric.ball (-1) l:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr a)];linarith only [lo,dl]
    exact (L h).le
  by_cases b:1<x
  · have h:x∈Metric.ball 1 r:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr b)];linarith only [hi,dr]
    exact (R h).le
  exact (half_lt_self hc).le.trans (F x ⟨le_of_not_gt a,le_of_not_gt b⟩)

theorem robust_endword {a c:ℝ} (ha:0<a) (ca:c<a) (m:ℕ) (enough:0<a*(m:ℝ)+a+min c 0):
    ∃δ κ:ℝ,0<δ ∧ 0<κ ∧ ∀x,|x|≤1+δ→κ*evenMass (m+1) x≤endWord a c m x:=by
  let f:=fun x=>endWord a c m x/evenMass (m+1) x
  have v(x:ℝ):0<evenMass (m+1) x:=zero_lt_one.trans_le (evenMass_first m x)
  have cf:Continuous f:=(endWord_cont a c m).div (evenMass_cont _) (fun x=>(v x).ne')
  obtain ⟨δ,κ,hδ,hκ,H⟩:=positive_near_unit f cf (fun x hx=>div_pos (endWord_positive ha ca m enough hx) (v x))
  exact ⟨δ,κ,hδ,hκ,fun x hx=>(le_div_iff₀ (v x)).mp (H x hx)⟩

theorem stable_pair_length (M:ℕ) (hM:0<M) {L:ℕ} (hL:M^2≤L):
    ∃u v:ℕ,L=u*M+v*(M+1):=by
  let v:=L%M
  let q:=L/M
  have vM:v<M:=Nat.mod_lt _ hM
  have Mq:M≤q:=(Nat.le_div_iff_mul_le hM).mpr (by simpa only [sq] using hL)
  have vq:v≤q:=vM.le.trans Mq
  refine ⟨q-v,v,?_⟩
  have eq:v+M*q=L:=Nat.mod_add_div _ _
  rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
  rw [←Nat.add_assoc,Nat.sub_add_cancel (Nat.mul_le_mul_right M vq)]
  exact eq.symm.trans (by ac_rfl)
#print axioms robust_endword
#print axioms stable_pair_length
end KiwiLean.R033
