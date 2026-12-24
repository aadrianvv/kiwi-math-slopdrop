import KiwiLean.R007.ShellSupport
import KiwiLean.R007.GaussianManyBlocks
import KiwiLean.R007.ClippedGeometricBudget
/-! Full survival and endpoint-truncated soft survival are within a
relative factor tending to one uniformly in the window length. No
normalization by a guessed persistence constant is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem finite_soft_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η : ℝ} (hη : 0<η) :
    ∃ c : ℝ, 0≤c ∧ ∀ {T D : ℝ}, 1≤T → 0≤D → ∀ (L : ℕ)
    {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    P.real {w | ∀ i, J (interior T (t i)) w ≤ k i+D*exp (-η*endDepth T (t i))} ≤
      exp (c*D*exp (-η)^L/(1-exp (-η))) *
      P.real {w | ∀ i, J (interior T (t i)) w ≤ k i+
        if ⌊endDepth T (t i)⌋₊ < L then D*exp (-η*endDepth T (t i)) else 0} := by
  obtain ⟨p,hp,p1,H⟩ := shell_support law
  let c := -log p
  have hc : 0≤c := neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨c,hc,?_⟩
  intro T D hT hD L ι _ t k ht hk
  let j := fun i => ⌊endDepth T (t i)⌋₊
  let n := ⌊T⌋₊+1
  let h := fun i => D*exp (-η*endDepth T (t i))
  let q := exp (-η)
  let v (i : ι) := k i + if j i<L then h i else 0
  let e (i : ℕ) := if L≤i then D*q^i else 0
  have qpos : 0<q := exp_pos _
  have small : q<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have he (m : ℕ) : 0≤e m := by dsimp [e];split <;> positivity
  have hv (i : ι) : 0≤v i := by
    dsimp [v];split <;> first | exact add_nonneg (hk i) (mul_nonneg hD (exp_pos _).le) | simpa only [add_zero] using hk i
  have inside (i : ι) : j i<n := Nat.lt_succ_of_le (Nat.floor_mono (endDepth_mem (ht i)).2)
  have price (i : ι) : h i ≤ D*q^(j i) := by
    unfold h q
    apply mul_le_mul_of_nonneg_left _ hD
    rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    rw [mul_comm (j i : ℝ)]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (endDepth_mem (ht i)).1) (neg_nonpos.mpr hη.le)
  have S := finite_block_comparison (eval_process law (interior T)) (fun _ => eval_meas J _)
    (fun _ => eval_mean law _) (finite_covariance_nonnegative law T) t v j e n
    (fun i _ => hv i) (fun m _ => he m) hp p1
    (fun m _ => H hT (fun i : {i // j i=m} => t i) m (fun i => ht i) (fun i => i.property))
  have filt : (Finset.range n).filter (fun m => L≤m)=Finset.Ico L n := by
    ext m;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,and_comm]
  have sum : ∑ m ∈ Finset.range n, min (e m) 1 ≤ D*q^L/(1-q) := by
    calc
      _ = ∑ m ∈ (Finset.range n).filter (fun m => L≤m), min (D*q^m) 1 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases z : L≤m <;> simp [e,z]
      _ ≤ _ := by rw [filt]; exact clipped_geometric_tail hD qpos.le small L n
  apply (measureReal_mono (s₂:={w | ∀ i, J (interior T (t i)) w ≤ v i + if j i<n then e (j i) else 0}) ?_ (measure_ne_top P _)).trans
  · refine S.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    apply exp_le_exp.mpr
    change c*_≤_
    calc
      _ ≤ c*(D*q^L/(1-q)) := mul_le_mul_of_nonneg_left sum hc
      _ = _ := by dsimp [q];ring
  · intro w hw i
    rw [ite_eq_left (inside i)]
    by_cases z : j i < L
    · simpa only [v,e,ite_eq_left z,ite_eq_right (Nat.not_le.mpr z),add_zero,h] using hw i
    · have heq : v i + e (j i)=k i+D*q^(j i) := by simp [v,e,z,Nat.le_of_not_gt z]
      rw [heq]
      exact (hw i).trans (add_le_add_left (price i) _)
#print axioms finite_soft_tail
end KiwiLean.R007.Gaussian
