import KiwiLean.R404.MultipointCauchyEstimate

/-! A local-limit identification valid for arbitrary marked atom arrays.
An actual positive volume tent is used as the averaging measure. Only
the marked and unmarked vague tests and a near-diagonal modulus enter;
in particular no density of the marked measure is an input. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter Finset Metric
open scoped Topology BigOperators Real

theorem finite_relative_tent_average {ι : Type*} (I : Finset ι) (p q w : ι→ℝ)
    (a ε : ℝ) (wp : ∀k∈I,0≤w k) (mass:0<∑ k∈I,p k*w k)
    (osc : ∀k∈I,w k≠0 → |q k-a*p k|≤ε*p k) :
    |(∑ k∈I,q k*w k)/(∑ k∈I,p k*w k)-a|≤ε := by
  let D := ∑k∈I,p k*w k
  let N := ∑k∈I,q k*w k
  have diff : N-a*D = ∑k∈I,(q k-a*p k)*w k := by
    dsimp only [N,D]
    rw [Finset.mul_sum]
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc]
  have small : |N-a*D|≤ε*D := by
    rw [diff]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have equality : (∑k∈I,(ε*p k)*w k)=ε*D := by simp only [mul_assoc,Finset.mul_sum,D]
    apply (Finset.sum_le_sum ?_).trans_eq equality
    intro k hk
    by_cases hw : w k=0
    · simp [hw]
    · rw [abs_mul,abs_of_nonneg (wp k hk)]
      exact mul_le_mul_of_nonneg_right (osc k hk hw) (wp k hk)
  change |N/D-a|≤ε
  rw [div_sub' mass.ne',abs_div,abs_of_pos mass]
  exact (div_le_iff₀ mass).mpr (by simpa only [mul_comm a D] using small)

theorem common_exact_limit_of_tents {σ X : Type*} [Nonempty σ] {l:Filter X} [NeBot l]
    (F : σ→X→ℝ)
    (windows : ∀ ε>0, ∃ (P Q : σ→X→ℝ) (p q : ℝ),0<p ∧
      (∀ j,Tendsto (P j) l (𝓝 p)) ∧ (∀ j,Tendsto (Q j) l (𝓝 q)) ∧
      ∀j,∀ᶠ i in l,|F j i - Q j i/P j i| ≤ ε) :
    ∃A:ℝ,∀j,Tendsto (F j) l (𝓝 A) := by
  apply common_limit_of_approximation F
  intro ε ep
  obtain ⟨P,Q,p,q,pp,hp,hq,osc⟩:=windows (ε/2) (half_pos ep)
  refine ⟨q/p,fun j=>?_⟩
  have h := (hq j).div (hp j) pp.ne'
  filter_upwards [osc j,Metric.tendsto_nhds.mp h (ε/2) (half_pos ep)] with i hi ha
  change dist (Q j i/P j i) (q/p)<ε/2 at ha
  rw [Real.dist_eq] at ha
  apply (abs_sub_le (F j i) (Q j i/P j i) (q/p)).trans
  linarith

#print axioms finite_relative_tent_average
#print axioms common_exact_limit_of_tents
end KiwiLean.R404.Shape
end
