import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/-! Contractive renewal with a convergent forcing term and coefficient,
and its regularly varying specialization for loss of true polynomial degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter
open scoped Topology

theorem affine_stability (x b r : ℕ → ℝ) (B R : ℝ)
    (step : ∀n,x (n+1)=b n+r n*x n)
    (force:Tendsto b atTop (𝓝 B)) (ratio:Tendsto r atTop (𝓝 R)) (con:|R|<1) :
    Tendsto x atTop (𝓝 (B/(1-R))) := by
  let c:=B/(1-R)
  let q:ℝ:=(1+|R|)/2
  have pq:0≤q:=by dsimp [q];positivity
  have uq:q<1:=by dsimp [q];linarith
  have rq:|R|<q:=by dsimp [q];linarith
  have Rlt:R<1:=(le_abs_self R).trans_lt con
  have fix:B+R*c-c=0:=by dsimp [c];field_simp [(sub_pos.mpr Rlt).ne'];ring
  have shift:Tendsto (fun n=>b n+r n*c-c) atTop (𝓝 0):=by
    simpa only [fix] using ((force.add (ratio.mul_const c)).sub_const c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have half:0<ε/2:=by positivity
  have δ:0<(1-q)*(ε/2):=mul_pos (sub_pos.mpr uq) half
  have h1:∀ᶠ n in atTop,|r n|<q:=ratio.abs.eventually_lt_const rq
  have h2:∀ᶠ n in atTop,|b n+r n*c-c|<(1-q)*(ε/2):=by
    simpa only [abs_zero] using shift.abs.eventually_lt_const (by simpa using δ)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (h1.and h2)
  have tail : ∀j:ℕ,|x (N+j)-c|≤q^j*|x N-c|+ε/2:=by
    intro j;induction j with
    | zero=> simpa using half.le
    | succ j ih=>
      obtain ⟨hr,he⟩:=hN (N+j) (Nat.le_add_right _ _)
      have ee:x (N+j+1)-c=r (N+j)*(x (N+j)-c)+(b (N+j)+r (N+j)*c-c):=by rw [step];ring
      change |x (N+j+1)-c|≤_
      rw [ee]
      calc
        _ ≤ |r (N+j)| * |x (N+j)-c|+|b (N+j)+r (N+j)*c-c| := by rw [←abs_mul];exact abs_add_le _ _
        _ ≤ q*(q^j*|x N-c|+ε/2)+(1-q)*(ε/2) :=
          add_le_add (mul_le_mul hr.le ih (abs_nonneg _) pq) he.le
        _ = _ := by rw [pow_succ];ring
  have dec : Tendsto (fun j:ℕ=>q^j*|x N-c|) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pq uq).mul_const |x N-c|
  obtain ⟨K,hK⟩:=eventually_atTop.1 (dec.eventually_lt_const half)
  refine ⟨N+K,fun n h=>?_⟩
  let j:=n-N
  have nj:n=N+j:=by dsimp [j];omega
  have kj:K≤j:=by dsimp [j];omega
  rw [Real.dist_eq,nj]
  exact (tail j).trans_lt (by linarith [hK j kj])

def degreeWeight (β:ℝ) (k:ℕ) : ℝ := ((k:ℝ)+1)^β

theorem degreeWeight_ratio (β:ℝ) :
    Tendsto (fun k:ℕ=>degreeWeight β (k+1)/degreeWeight β k) atTop (𝓝 1) := by
  have add : Tendsto (fun k:ℕ=>(1:ℝ)+1/((k:ℝ)+1)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have pow:= (Real.continuousAt_rpow_const (1:ℝ) β (Or.inl one_ne_zero)).tendsto.comp add
  convert pow using 1
  · funext k;unfold degreeWeight
    rw [←Real.div_rpow (by positivity) (by positivity)]
    congr 1;push_cast;field_simp
  · simp

theorem weighted_renewal (x b:ℕ→ℝ) (β r B:ℝ) (hr:|r|<1)
    (run:∀k,x (k+1)=b (k+1)+r*x k)
    (hb:Tendsto (fun k=>degreeWeight β k*b k) atTop (𝓝 B)) :
    Tendsto (fun k=>degreeWeight β k*x k) atTop (𝓝 (B/(1-r))) := by
  apply affine_stability (fun k=>degreeWeight β k*x k) (fun k=>degreeWeight β (k+1)*b (k+1))
    (fun k=>r*(degreeWeight β (k+1)/degreeWeight β k)) B r
  · intro k;rw [run];have h:degreeWeight β k ≠ 0:= (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [h]
  · exact hb.comp (tendsto_add_atTop_nat 1)
  · simpa using (degreeWeight_ratio β).const_mul r
  · exact hr
#print axioms affine_stability
#print axioms weighted_renewal
end KiwiLean.R033
