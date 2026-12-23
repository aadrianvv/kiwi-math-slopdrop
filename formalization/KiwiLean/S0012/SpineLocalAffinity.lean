import KiwiLean.S0012.LocalDefectEvent

/-! A single separated child yields an affinity loss even for
subprobability vectors, so no additional support identity is needed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem single_defect_affinity {ι : Type*} (I : Finset ι) (m u : ι→ℝ)
    (hm : ∀ i∈I,0≤m i) (hu : ∀ i∈I,0≤u i)
    (hms : ∑ i∈I,m i≤1) (hus : ∑ i∈I,u i≤1)
    (i : ι) (hi : i∈I) (δ : ℝ) (hδ : 0≤δ) (hd : δ≤|m i-u i|) :
    hellinger I m u≤1-δ^2/8 := by
  have hm1 : m i≤1 := (Finset.single_le_sum hm hi).trans hms
  have hu1 : u i≤1 := (Finset.single_le_sum hu hi).trans hus
  have hM : Real.sqrt (m i)≤1 := by simpa using Real.sqrt_le_sqrt hm1
  have hU : Real.sqrt (u i)≤1 := by simpa using Real.sqrt_le_sqrt hu1
  let f (i : ι):= (Real.sqrt (m i)-Real.sqrt (u i))^2
  have hsingle : δ≤2*|Real.sqrt (m i)-Real.sqrt (u i)| := by
    have e : |m i-u i|=|Real.sqrt (m i)-Real.sqrt (u i)| *(Real.sqrt (m i)+Real.sqrt (u i)) := by
      rw [←abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),←abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt (hm i hi),Real.sq_sqrt (hu i hi)]
    rw [e] at hd
    exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hM hU) (abs_nonneg (Real.sqrt (m i)-Real.sqrt (u i)))])
  have hs : δ^2/4≤f i := by
    dsimp [f]
    have H : δ/2≤|Real.sqrt (m i)-Real.sqrt (u i)| := by linarith
    have HH := (sq_le_sq₀ (show 0≤δ/2 by positivity) (abs_nonneg _)).mpr H
    rw [sq_abs] at HH
    nlinarith
  have H := hs.trans (Finset.single_le_sum (f:=f) (fun j _=>sq_nonneg _) hi)
  have E : ∑ j∈I,f j=(∑ j∈I,m j)+(∑ j∈I,u j)-2*hellinger I m u := by
    unfold f hellinger
    have E₁ : ∀ j∈I,(Real.sqrt (m j)-Real.sqrt (u j))^2=m j+u j-2*Real.sqrt (m j*u j) := by
      intro j hj
      rw [Real.sqrt_mul (hm j hj)]
      nlinarith [Real.sq_sqrt (hm j hj),Real.sq_sqrt (hu j hj)]
    rw [Finset.sum_congr rfl E₁,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [E] at H
  linarith

#print axioms single_defect_affinity
end
end KiwiLean.S0012
