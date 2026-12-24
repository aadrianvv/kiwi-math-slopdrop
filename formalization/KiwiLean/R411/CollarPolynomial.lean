import KiwiLean.R411.CollarTaylor

/-! # The polynomial belonging to a frozen jet -/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Polynomial Finset

variable {F : ℝ → ℝ} {n m q : ℕ} {b L : ℝ}

theorem polynomial_jet (hn : 0 < n) (F : ℝ → ℝ) (b : ℝ) :
    ∃ p : ℝ[X], p.natDegree < n ∧ ∀ i < n, jets p b i = iteratedDeriv i F b := by
  let a := fun i : ℕ => iteratedDeriv i F b / (i.factorial:ℝ)
  let r : ℝ[X] := ∑ i ∈ range n, C (a i) * X^i
  have hd : r.natDegree ≤ n-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    have := mem_range.mp hi
    omega
  refine ⟨taylor (-b) r,by rw [natDegree_taylor]; omega,?_⟩
  intro i hi
  rw [jet_coeff,taylor_taylor,add_neg_cancel,taylor_zero]
  unfold r
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,Finset.mem_range,hi,ite_true,a]
  field_simp

theorem frozen_polynomial (hn : 0 < n) (hf : ContDiff ℝ (n-1:ℕ) F)
    (ht : ∀ t ∈ Icc 0 b, iteratedDeriv (n-1) F t = iteratedDeriv (n-1) F b) :
    ∃ p : ℝ[X], p.natDegree < n ∧ EqOn F (fun t => p.eval t) (Icc 0 b) ∧
      ∀ i < n, jets p b i = iteratedDeriv i F b := by
  obtain ⟨p,hp,he⟩ := polynomial_jet hn F b
  have hh (i : ℕ) (hi : i ≤ n-1) (t : ℝ) (hu : t ∈ Icc 0 b) :
      iteratedDeriv i F t = (derivative^[i] p).eval t := by
    induction hi using Nat.decreasingInduction generalizing t with
    | self =>
      have hd := natDegree_iterate_derivative p (n-1)
      have hd' := eq_C_of_natDegree_eq_zero
        (show (derivative^[n-1] p).natDegree = 0 by omega)
      rw [ht t hu,←he _ (by omega),jets,hd',eval_C,eval_C]
    | of_succ j hj ih =>
      rcases hu.2.eq_or_lt with h|h
      · subst t
        exact (he _ (by omega)).symm
      let g := fun t => iteratedDeriv j F t - (derivative^[j] p).eval t
      have hd := (contDiff_nat_iff_iteratedDeriv.mp hf).2 j (by omega)
      have hdiff (x : ℝ) := (hd x).hasDerivAt.sub ((derivative^[j] p).hasDerivAt x)
      have hz (x : ℝ) (hx : x ∈ Ioo t b) : HasDerivAt g 0 x := by
        have ha := hdiff x
        rw [←iteratedDeriv_succ,ih x ⟨hu.1.trans hx.1.le,hx.2.le⟩,
          Function.iterate_succ_apply',sub_self] at ha
        exact ha
      obtain ⟨_,_,hs⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h
        (fun x _ => (hdiff x).continuousAt.continuousWithinAt) hz
      have hb : g b = 0 := sub_eq_zero.mpr (he _ (by omega)).symm
      have ht' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hs
      rw [zero_mul,hb,zero_sub] at ht'
      exact sub_eq_zero.mp (neg_eq_zero.mp ht'.symm)
  exact ⟨p,hp,fun t ht => by simpa using hh 0 (by omega) t ht,he⟩

theorem initial_of_run (hn : 0 < n) (hf : ContDiff ℝ (n-1:ℕ) F)
    (ht : ∀ t ∈ Icc 0 b, iteratedDeriv (n-1) F t = iteratedDeriv (n-1) F b)
    (hno : ¬ Slopes (iteratedDeriv (n-1) F) b L (-((-1:ℝ)^n)) (m+1))
    (h : Signs F b L ((-1:ℝ)^q) (n-q+m)) (hq : q < n)
    (z : ℕ → ℝ) (hc : Capped n b q z) (ho : ∀ i < q, ∀ j < q, i < j → z i < z j)
    (hb : ∀ i < q, z i ∈ Icc 0 b) (hz : ∀ i < q, F (z i) = 0) :
    InitialCone n b F := by
  obtain ⟨p,hp,he,hj⟩ := frozen_polynomial hn hf ht
  refine ⟨p,?_,he⟩
  by_cases hp' : p = 0
  · rw [hp']; exact Cone.zero
  have hu := h.jet hf (by rwa [←pow_add,Nat.add_sub_of_le hq.le])
  rw [Nat.sub_add_cancel hn] at hu
  refine Cone.of_roots hc hq hp' hp ho (fun i hi => (hb i hi).2) (fun i hi =>
    (he (hb i hi)).symm.trans (hz i hi)) ?_
  obtain ⟨j,hm,ho',hs⟩ := hu
  exact ⟨j,hm,ho',fun i hi => by rw [hj _ (hm i hi)]; exact hs i hi⟩

#print axioms initial_of_run
end KiwiLean.R411.Collar
