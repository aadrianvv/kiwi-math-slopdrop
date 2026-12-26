import KiwiLean.R033.CltCascade
/-! Non-identically distributed, independent triangular-array letters: the
smooth-test replacement cost is additive in the actual per-letter prices.
Each variance can be different. The reference law is an actual convolution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory

def arraySumLaw (ν:ℕ→Measure ℝ):ℕ→Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => ν n ∗ arraySumLaw ν n

instance arraySumLaw_prob (ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (ν i)] (n:ℕ):
    IsProbabilityMeasure (arraySumLaw ν n):=by
  induction n with
  | zero=>change IsProbabilityMeasure (Measure.dirac (0:ℝ));infer_instance
  | succ n ih=>let _:=ih;change IsProbabilityMeasure (ν n ∗ arraySumLaw ν n);infer_instance

theorem replace_array_steps (μ ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (μ i)]
    [∀i,IsProbabilityMeasure (ν i)] (v:ℝ) (e:ℕ→ℝ)
    (H:∀i x,|stepAvg (μ i) x v-stepAvg (ν i) x v|≤e i) (n:ℕ) (x:ℝ):
    |stepAvg (arraySumLaw μ n) x v-stepAvg (arraySumLaw ν n) x v|≤∑i∈range n,e i:=by
  induction n generalizing x with
  | zero=>simp [arraySumLaw]
  | succ n ih=>
    change |stepAvg (μ n ∗ arraySumLaw μ n) x v-stepAvg (ν n ∗ arraySumLaw ν n) x v|≤_
    have a:=contraction_of_common_letter (arraySumLaw μ n) (μ n) (ν n) v (e n) (H n) x
    rw [Measure.conv_comm (arraySumLaw μ n) (μ n),Measure.conv_comm (arraySumLaw μ n) (ν n)] at a
    have b:=contraction_of_common_letter (ν n) (arraySumLaw μ n) (arraySumLaw ν n) v (∑i∈range n,e i) ih x
    calc
      _ ≤ |stepAvg (μ n ∗ arraySumLaw μ n) x v-stepAvg (ν n ∗ arraySumLaw μ n) x v|+
          |stepAvg (ν n ∗ arraySumLaw μ n) x v-stepAvg (ν n ∗ arraySumLaw ν n) x v|:=abs_sub_le _ _ _
      _ ≤ _ :=by rw [sum_range_succ,add_comm (∑i∈range n,e i)];exact add_le_add a b

theorem triangular_lindeberg (μ ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (μ i)]
    [∀i,IsProbabilityMeasure (ν i)] (v:ℝ)
    (i1:∀i,Integrable (fun z:ℝ=>z) (μ i)) (i2:∀i,Integrable (fun z:ℝ=>z^2) (μ i))
    (i3:∀i,Integrable (fun z:ℝ=>|z|^3) (μ i)) (j1:∀i,Integrable (fun z:ℝ=>z) (ν i))
    (j2:∀i,Integrable (fun z:ℝ=>z^2) (ν i)) (j3:∀i,Integrable (fun z:ℝ=>|z|^3) (ν i))
    (m1:∀i,(∫z,z ∂μ i)=∫z,z ∂ν i) (m2:∀i,(∫z,z^2 ∂μ i)=∫z,z^2 ∂ν i)
    (n:ℕ) (x:ℝ):
    |stepAvg (arraySumLaw μ n) x v-stepAvg (arraySumLaw ν n) x v|≤
      ((4/3:ℝ)*|v|^3)*∑i∈range n,((∫z,|z|^3 ∂μ i)+(∫z,|z|^3 ∂ν i)):=by
  rw [Finset.mul_sum]
  exact replace_array_steps μ ν v _ (fun i y=>one_lindeberg_step (μ i) (ν i) y v
    (i1 i) (i2 i) (i3 i) (j1 i) (j2 i) (j3 i) (m1 i) (m2 i)) n x
#print axioms triangular_lindeberg
end KiwiLean.R033
