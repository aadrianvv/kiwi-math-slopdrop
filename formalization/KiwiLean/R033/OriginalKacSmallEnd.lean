import KiwiLean.R033.ActualKacSmallEnd
import KiwiLean.R033.IIDCovariance
import Mathlib.Probability.HasLaw
/-! Restatement on an arbitrary original iid probability space, in terms
of polynomial evaluation at every real point of the compact test set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem kac_original_space_small_end {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ):
    ∃a C:ℝ,0<a ∧ 0<C ∧ ∀(N n:ℕ),0<N→2*N≤n→∀(I:Set ℝ),IsCompact I→∀{d δ:ℝ},0≤d→d≤1→
    (∀x∈I,d≤|x|)→0≤δ→2*δ<a*d^(2*N)→
    μ.real {ω|(∀x∈I,-δ≤(kac n (fun i=>X i ω)).eval x)∧∃x∈I,(kac n (fun i=>X i ω)).eval x≤δ} ≤ C/√(N:ℝ):=by
  obtain ⟨a,C,ha,hC,D⟩:=finite_kac_small_end ν nc
  refine ⟨a,C,ha,hC,?_⟩
  intro N n hN nN I hI d δ hd d1 sep ep gap
  let f:=fun ω (i:Fin n)=>X i ω
  have law:HasLaw f (Measure.pi (fun _:Fin n=>ν)) μ:=(ind.precomp (g:=fun i:Fin n=>i.val) Fin.val_injective).hasLaw_pi (fun i=>iid i.val)
  have eq (w x):finiteKac n (f w) x=(kac n (fun i=>X i w)).eval x:=by
    unfold finiteKac;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>X j w*x^j) n]
  have P:=law.measureReal_eq (p:=fun v=>v∈kacNear n I δ) (kacNear_closed n I hI δ).measurableSet
  simp only [kacNear,Set.mem_ofPred,eq] at P
  exact P.trans_le (D N n hN nN I hI hd d1 sep ep gap)
#print axioms kac_original_space_small_end
end KiwiLean.R033
