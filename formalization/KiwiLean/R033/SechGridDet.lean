import KiwiLean.R033.PfaffianTotal
import KiwiLean.R033.SpinRecursion

/-! Exact orthant determinant for an even grid of the stationary sech process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem spin_orthant {ι : Type*} [Fintype ι] (G : PathLaw stationary) (t : ι → ℝ) :
    2 ^ Fintype.card ι * G.μ.real {w | ∀ i, G.X (t i) w ≤ 0} =
      ∑ S ∈ Finset.univ.powerset, (-1 : ℝ)^S.card * spinMoment G S t := by
  classical
  let A := {w | ∀ i, G.X (t i) w ≤ 0}
  have ma : MeasurableSet A := by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (G.meas _) measurable_const
  have eq (w : G.Ω) :
      A.indicator (fun _ => (2 : ℝ)^Fintype.card ι) w =
        ∑ S ∈ Finset.univ.powerset, (-1 : ℝ)^S.card *
          spinProd S (fun i => G.X (t i) w) := by
    have e : A.indicator (fun _ => (2 : ℝ)^Fintype.card ι) w =
        ∏ i : ι, (-spin (G.X (t i) w) + 1) := by
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        have e2 (i) : -spin (G.X (t i) w) + 1 = 2 := by simp [spin,hw i]; norm_num
        simp_rw [e2]
        simp
      · rw [indicator_of_notMem hw]
        change ¬∀ i, G.X (t i) w ≤ 0 at hw
        push Not at hw
        obtain ⟨i,hi⟩ := hw
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [spin,hi.not_ge])
    rw [e,Finset.prod_add]
    simp [Finset.prod_neg,spinProd]
  have int (S : Finset ι) : Integrable (fun w => (-1:ℝ)^S.card *
      spinProd S (fun i => G.X (t i) w)) G.μ :=
    (integrable_spinProd S (fun i => G.meas (t i))).const_mul _
  have e := integral_congr_ae (ae_of_all G.μ eq)
  rw [integral_indicator ma,setIntegral_const,smul_eq_mul,mul_comm,
    integral_finsetSum _ (fun S _ => int S)] at e
  simp_rw [integral_const_mul] at e
  exact e

theorem sech_grid_pfaffian (G : PathLaw stationary) (N : ℕ) {h : ℝ} (hp : 0 < h) :
    PfaffianWitness (sechGridA N h) (fun I =>
      spinMoment G I (fun i => (i.val : ℝ) * h)) where
  skew := fun i j => by
    change pfOrder i j * _ = -(pfOrder j i * _)
    rw [pfOrder_skew,neg_mul,add_comm (i.val-j.val)]
  empty := by simp [spinMoment,spinProd]
  first := by
    intro k I hi
    have ht : StrictMono (fun i : Fin N => (i.val : ℝ) * h) :=
      fun i j l => mul_lt_mul_of_pos_right (by exact_mod_cast Fin.mk_lt_mk.mp l) hp
    rw [spinMoment_recursion G I ht hi,pfContract]
    refine Finset.sum_congr rfl fun j hj => ?_
    have l := hi j hj
    have kle : k.val ≤ j.val := Nat.le_of_lt l
    have a : sechGridA N h k j = jumpTail (j.val*h-k.val*h) := by
      simp only [sechGridA,Matrix.of_apply,sechGridS,ite_eq_left l,one_mul,
        Nat.sub_eq_zero_of_le kle,zero_add]
      rw [←jumpTail_alpha hp.le,Nat.cast_sub kle,sub_mul]
    rw [a]

theorem sech_grid_det (G : PathLaw stationary) (N : ℕ) (h : ℝ) (ne : Even N) (hp : 0 < h) :
    4^N * sechGridPrice G N h ^ 2 = (1 - sechGridS N * sechGridA N h).det := by
  have t := (sech_grid_pfaffian G N hp).total (by simpa using ne)
  have e := spin_orthant G (fun i : Fin N => (i.val : ℝ) * h)
  rw [Fintype.card_fin] at e
  rw [←e,mul_pow,←pow_mul,mul_comm N 2,pow_mul,show (2:ℝ)^2=4 by norm_num] at t
  exact t

#print axioms sech_grid_det
end KiwiLean.R033
