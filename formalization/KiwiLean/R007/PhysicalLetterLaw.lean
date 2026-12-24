import KiwiLean.R007.GeometricReplacement
import KiwiLean.R033.CltInput
/-! Identifies the mixed convolution estimate with the sum of the
actual, independently sampled partition counts. The argument works
for arbitrary finite non-identical coordinate laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem finite_mixed_sum_law {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {n:ℕ} (X:Fin n→Ω→ℝ) (ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (ν i)]
    (I:iIndepFun X P) (M:∀i,Measurable (X i)) (H:∀i,HasLaw (X i) (ν i.val) P):
    HasLaw (∑i:Fin n,X i) (arraySumLaw ν n) P := by
  classical
  let S(j:ℕ):Finset (Fin n):=univ.filter (fun i=>i.val<j)
  have byPrefix(j:ℕ)(hj:j≤n):HasLaw (∑i∈S j,X i) (arraySumLaw ν j) P:=by
    induction j with
    | zero=>
      rw [show S 0=∅ by simp [S],Finset.sum_empty,arraySumLaw]
      apply (hasLaw_dirac_of_ae_eq (X:=fun _:Ω=>(0:ℝ)) (P:=P) (Filter.EventuallyEq.rfl)).congr
      filter_upwards [] with x;rfl
    | succ j ih=>
      let k:Fin n:=⟨j,by omega⟩
      have E:S (j+1)=insert k (S j):=by
        ext i;simp only [S,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · intro h
          by_cases eq:i.val=j
          · exact Or.inl (Fin.ext eq)
          · exact Or.inr (by omega)
        · rintro (rfl|h)
          · exact Nat.lt_succ_self _
          · omega
      have N:k∉S j:=by simp [S,k]
      rw [E,sum_insert N,arraySumLaw]
      exact (I.indepFun_finsetSum_of_notMem M N).symm.hasLaw_add (H k) (ih (by omega))
  have E:S n=univ:=by ext i;simp [S]
  simpa only [E] using byPrefix n (le_refl _)

theorem physical_letter_statistic (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ):
    MeasurePreserving (centeredStatistic (fun i:Fin d=>p i.val) (fun i=>w i.val))
      (blockLaw (fun i:Fin d=>p i.val)) (arraySumLaw (fun j=>letterLaw (p j) (w j)) d) := by
  let G(i:Fin d):Measure ℕ:=geometricMeasure (p i.val)
  let : IsProbabilityMeasure (blockLaw (fun i:Fin d=>p i.val)):=by unfold blockLaw;infer_instance
  let f(i:Fin d)(x:ℕ):ℝ:=w i.val*centeredGeo (p i.val) x
  let X(i:Fin d)(v:Fin d→ℕ):ℝ:=f i (v i)
  have I:iIndepFun X (blockLaw (fun i:Fin d=>p i.val)):=iIndepFun_pi (μ:=G) (X:=f)
    (fun i=>(measurable_of_countable _).aemeasurable)
  have H i:HasLaw (X i) (letterLaw (p i.val) (w i.val)) (blockLaw (fun i:Fin d=>p i.val)):=by
    have H1:HasLaw (Function.eval i) (G i) (Measure.pi G):=(measurePreserving_eval G i).hasLaw
    have H2:HasLaw (f i) (letterLaw (p i.val) (w i.val)) (G i):=hasLaw_map (measurable_of_countable _).aemeasurable
    exact H2.fun_comp H1
  have P:=finite_mixed_sum_law X (fun j=>letterLaw (p j) (w j)) I (fun i=>measurable_of_countable _) H
  apply HasLaw.measurePreserving _ (measurable_of_countable _)
  apply P.congr
  filter_upwards [] with v
  simp [centeredStatistic,Finset.sum_apply,X,f]

#print axioms finite_mixed_sum_law
#print axioms physical_letter_statistic
end KiwiLean.R007.BlockFourier
