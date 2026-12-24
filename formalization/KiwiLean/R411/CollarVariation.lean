import KiwiLean.R411.CollarSigns

/-! # Sign variation at a junction

A run on the right, together with a bound on the final slopes, forces
an alternating subsequence in the initial polynomial's Taylor jet.
Dividing by a linear factor rooted on the left preserves this run.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Polynomial

variable {F : ℝ → ℝ} {b L s z : ℝ} {m q n : ℕ} {p : ℝ[X]}

theorem Signs.jet (hf : ContDiff ℝ n F) (h : Signs F b L s (q+m))
    (hno : ¬ Slopes (iteratedDeriv n F) b L (-(s*(-1)^q)) (m+1)) :
    CoeffSigns (fun i => iteratedDeriv i F b) (n+1) s q := by
  induction n generalizing F s q with
  | zero =>
    rw [iteratedDeriv_zero] at hno
    cases q with
    | zero => exact CoeffSigns.zero _ _ _
    | succ q =>
      have hh : Signs F b L s (q+m+1) := by rwa [show q+m+1 = q+1+m by omega]
      have hp : 0 < s*F b := by
        by_contra! h'
        have ht := hh.prepend h'
        rw [show q+m+1 = q+1+m by omega] at ht
        exact hno ht.last
      cases q with
      | zero => exact CoeffSigns.cons (CoeffSigns.zero _ _ _) (by simpa)
      | succ q =>
        have ht := hh.slopes
        have he : s*(-1:ℝ)^(q+1+1) = -s*(-1:ℝ)^(q+1) := by rw [pow_succ _ (q+1)]; ring
        rw [he] at hno
        exact (hno ht.last).elim
  | succ n ih =>
    rw [iteratedDeriv_succ'] at hno
    obtain ⟨hd,hf'⟩ := smooth_succ.mp hf
    cases q with
    | zero => exact CoeffSigns.zero _ _ _
    | succ q =>
      have hh : Signs F b L s (q+m+1) := by rwa [show q+m+1 = q+1+m by omega]
      rcases lt_or_ge 0 (s*F b) with hp|hp
      · apply CoeffSigns.cons _ (by simpa)
        simp only [iteratedDeriv_succ']
        rw [show s*(-1:ℝ)^(q+1) = -s*(-1)^q by rw [pow_succ]; ring] at hno
        exact ih hf' (hh.slopes.signs hd) hno
      · apply CoeffSigns.skip
        simp only [iteratedDeriv_succ']
        have ht := (hh.prepend hp).signs hd
        rw [show q+m+1 = q+1+m by omega] at ht
        exact ih hf' ht hno

def jets (p : ℝ[X]) (b : ℝ) (i : ℕ) := (derivative^[i] p).eval b

theorem jets_linear (p : ℝ[X]) (b z : ℝ) (i : ℕ) :
    jets ((X-C z)*p) b (i+1) =
      (b-z)*jets p b (i+1) + ((i:ℝ)+1)*jets p b i := by
  have he (j : ℕ) :
      derivative^[j+1] ((X-C z)*p) = (X-C z)*(derivative^[j+1] p) +
        C ((j:ℝ)+1)*(derivative^[j] p) := by
    induction j with
    | zero => simp [derivative_mul,add_comm]
    | succ j ih =>
      rw [Function.iterate_succ_apply' _ (j+1),ih,map_add,derivative_mul,derivative_mul]
      simp only [map_sub,derivative_X,derivative_C,derivative_one,sub_zero,one_mul,zero_mul,zero_add,
        Function.iterate_succ_apply',Nat.cast_succ,map_add,map_one]
      ring
  rw [jets,he,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C]
  rfl

theorem CoeffSigns.divide (h : CoeffSigns (jets ((X-C z)*p) b) (n+1) s q)
    (hd : p.natDegree < n) (hz : z ≤ b) : CoeffSigns (jets p b) n s q := by
  obtain ⟨j,hj,ho,hs⟩ := h
  have he (i : ℕ) : ∃ t : ℕ, i < q →
      t ≤ j i ∧ j i ≤ t+1 ∧ t < n ∧ 0 < s*(-1)^i*jets p b t := by
    by_cases hi : i < q
    · have hp := hs i hi
      have hm := hj i hi
      by_cases h : 0 < s*(-1)^i*jets p b (j i)
      · have ht : j i < n := by
          by_contra! hn
          rw [jets,iterate_derivative_eq_zero (hd.trans_le hn),eval_zero,mul_zero] at h
          exact lt_irrefl _ h
        exact ⟨j i,fun _ => ⟨le_rfl,by omega,ht,h⟩⟩
      have h' := le_of_not_gt h
      cases hj' : j i with
      | zero =>
        rw [hj',jets,Function.iterate_zero_apply,eval_mul,eval_sub,eval_X,eval_C] at hp
        rw [hj',jets,Function.iterate_zero_apply] at h'
        have hu := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) h'
        exact False.elim (by linarith only [hp,hu])
      | succ t =>
        refine ⟨t,fun _ => ⟨by omega,by omega,by omega,?_⟩⟩
        rw [hj',jets_linear] at hp
        rw [hj'] at h'
        apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (t:ℝ)+1)
        linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) h']
    · exact ⟨0,fun h => (hi h).elim⟩
  choose t ht using he
  refine ⟨t,fun i hi => (ht i hi).2.2.1,?_,fun i hi => (ht i hi).2.2.2⟩
  intro i hi
  obtain ⟨hu,_,_,hp⟩ := ht i (by omega)
  obtain ⟨_,hl,_,hp'⟩ := ht (i+1) hi
  have hoo := ho i hi
  by_contra! he
  rw [show t (i+1) = t i by omega,pow_succ] at hp'
  linarith only [hp,hp']

#print axioms Signs.jet
#print axioms CoeffSigns.divide
end KiwiLean.R411.Collar
