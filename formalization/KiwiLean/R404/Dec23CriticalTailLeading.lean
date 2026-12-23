import KiwiLean.R404.Dec23PowerTauberian
import KiwiLean.R404.Dec23CriticalLocalUpper
import KiwiLean.R404.Dec23FinitePhysicalTail

/-! The critical pointwise mass limit is equivalent to the one
macroscopic critical volume-tail normalization. No off-critical GPS,
counterfactual arm event or positivity supplier is an assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem finite_tail_difference_eq_neg_mass (p:Icc (0:ℝ) 1) (n:ℕ):
    diff 1 (finiteClusterVolumeTail p) n = -fullVolumeMass p n:=by
  let f:=fun k=>fullVolumeMass p (n+k)
  have tail:HasSum (fun k:ℕ=>f (k+1)) (finiteClusterVolumeTail p (n+1)):=by
    simpa only [f,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hasSum_finiteClusterVolumeTail p (n+1)
  have e:finiteClusterVolumeTail p n=fullVolumeMass p n+finiteClusterVolumeTail p (n+1):=by
    simpa only [f,Nat.add_zero] using (hasSum_finiteClusterVolumeTail p n).unique (HasSum.zero_add (f:=f) tail)
  change finiteClusterVolumeTail p (n+1)-finiteClusterVolumeTail p n=_
  linarith

theorem critical_atom_of_tail_amplitude {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (tail:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  let q:=fullVolumeMass critical
  let t:=finiteClusterVolumeTail critical
  have b (j:ℕ):∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(1+5/91+(j:ℝ))*|diff j q n|≤B:=
    critical_local_difference_upper_from_disk hc disk j
  have d1 (n:ℕ):diff 1 t n= -q n:=finite_tail_difference_eq_neg_mass critical n
  have d2 (n:ℕ):diff 2 t n= -diff 1 q n:=by
    change diff 1 t (n+1)-diff 1 t n= -(q (n+1)-q n)
    rw [d1,d1]
    ring
  obtain ⟨A,_,hA⟩:=b 0
  obtain ⟨B,hB,h⟩:=b 1
  have first:∃ X:ℝ,∀ᶠ n:ℕ in atTop,(n:ℝ)^((5/91:ℝ)+1)*|diff 1 t n|≤X:=by
    refine ⟨A,?_⟩
    filter_upwards [hA] with n nn
    simpa only [d1,abs_neg,diff,Nat.cast_zero,add_zero,add_comm (5/91:ℝ) 1] using nn
  have second:∃ X:ℝ,0≤X ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^((5/91:ℝ)+2)*|diff 2 t n|≤X:=by
    refine ⟨B,hB,?_⟩
    filter_upwards [h] with n nn
    simpa only [d2,abs_neg,Nat.cast_one,show (1+5/91+1:ℝ)=5/91+2 by norm_num] using nn
  have D:=power_tauberian_difference t (by norm_num:(0:ℝ)≤5/91) tail first second
  simpa only [d1,mul_neg,neg_neg,neg_mul,add_comm (5/91:ℝ) 1,diff,Nat.cast_zero,add_zero,q] using D.neg
/-- In particular, at zero tilt the exact asymptotic for lattice cluster
numbers and the raw cumulative asymptotic determine one another. A
two-sided order estimate alone is deliberately not turned into a limit. -/
theorem critical_mass_limit_iff_tail_limit {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)) ↔
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) := by
  constructor
  · intro h
    have H:=finiteClusterVolumeTail_tendsto_of_scaled_mass critical (by norm_num:(0:ℝ)<5/91) h
    convert H using 2 <;> ring
  · exact critical_atom_of_tail_amplitude hc disk

#print axioms finite_tail_difference_eq_neg_mass
#print axioms critical_atom_of_tail_amplitude
#print axioms critical_mass_limit_iff_tail_limit
end KiwiLean.R404.Triangular.RecordCross
end
