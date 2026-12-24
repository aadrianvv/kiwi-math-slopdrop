import KiwiLean.R411.DifferencePasses

/-! # From sign samples of the scalar kernel to actual contacts

Uniform continuity separates opposite contacts. Consequently arbitrarily
short supporting intervals suffice, even when two consecutive intervals
in the finite-difference construction overlap.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter
open scoped Topology

def Contacts (F : ℝ → ℝ) (L s : ℝ) (m : ℕ) :=
  ∃ Y : ℕ → ℝ, (∀ i < m, Y i ∈ Icc 0 L) ∧
    (∀ i < m, ∀ j < m, i < j → Y i < Y j) ∧ ∀ i < m, F (Y i) = s*(-1)^i

variable {L : ℝ} {F : ℝ → ℝ} {μ : StrongDual ℝ (Values L)} {b u l s : ℝ}
    {m n : ℕ} {hs : List ℝ}

theorem separated (hf : Continuous F) (L : ℝ) : ∃ δ > 0,
    ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |F x - F y| = 2 → δ ≤ |x-y| := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 L) hf.continuousOn)
    2 (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy he
  by_contra! h
  have hh := hu x hx y hy (show dist x y < δ by rwa [Real.dist_eq])
  rw [Real.dist_eq,he] at hh
  exact lt_irrefl _ hh

private theorem close_sign (hf : Continuous F) (l : ℝ) : ∃ δ > 0,
    ∀ x : ℝ, l ≤ x → x < l+δ → |F x| = 1 → F l = F x := by
  have he (r : ℝ) : ∀ᶠ x in 𝓝 l, F x = r → F l = r := by
    by_cases h : F l = r
    · exact Eventually.of_forall fun _ _ => h
    · exact (hf.continuousAt.eventually_ne h).mono fun _ hx hx' => (hx hx').elim
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp ((he 1).and (he (-1)))
  refine ⟨δ,hδ,?_⟩
  intro x hx hx' h
  have hv := @hu x (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  rcases le_total 0 (F x) with h'|h'
  · rw [abs_of_nonneg h'] at h
    exact (hv.1 h).trans h.symm
  · rw [abs_of_nonpos h',neg_eq_iff_eq_neg] at h
    exact (hv.2 h).trans h.symm

private theorem sign_gap (hs : |s| = 1) (i : ℕ) :
    |s*(-1)^i-s*(-1)^(i+1)| = 2 := by
  rw [pow_succ,show s*(-1)^i-s*((-1)^i * -1) = 2*(s*(-1)^i) by ring,abs_mul,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,hs]
  norm_num

theorem transfer (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 2 ≤ n) (hl : 0 ≤ l) (hs : |s| = 1)
    (he : ∀ ε > 0, ∃ d : List ℝ, Positive d ∧ d.length = n ∧ d.sum < ε ∧
      Signal (fd d (kernel n μ)) s l m) : Contacts F l s m := by
  obtain ⟨δ,hδ,sep⟩ := separated hf.1.1.continuous L
  obtain ⟨r,hr,hclose⟩ := close_sign hf.1.1.continuous l
  obtain ⟨d,hp,hn',hd,x,hx,ho,hv⟩ := he (min δ r) (lt_min hδ hr)
  have ht (i : ℕ) : ∃ t, i < m → t ∈ Icc 0 L ∩ Icc (x i) (x i+d.sum) ∧
      F t = s*(-1)^i := by
    by_cases hi : i < m
    · obtain ⟨t,hm,ht⟩ := fd_contact h hf hn hp hn' (by simp [abs_mul,hs]) (hv i hi)
      exact ⟨t,fun _ => ⟨hm,ht⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose t ht' using ht
  have hval (i : ℕ) (hi : i < m) : F (min (t i) l) = s*(-1)^i := by
    obtain ⟨hm,hh⟩ := ht' i hi
    rcases le_total (t i) l with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h,hclose (t i) h (by linarith [hm.2.2,hx i hi,(lt_min_iff.mp hd).2])
      (by simp [hh,abs_mul,hs]),hh]
  have hstep (i : ℕ) (hi : i+1 < m) : min (t i) l < min (t (i+1)) l := by
    obtain ⟨hm,hh⟩ := ht' i (by omega)
    obtain ⟨hm',hh'⟩ := ht' (i+1) hi
    have hu := sep _ hm.1 _ hm'.1 (by rw [hh,hh',sign_gap hs])
    have hv : t i < t (i+1) := by
      by_contra! h'
      rw [abs_of_nonneg (sub_nonneg.mpr h')] at hu
      linarith [hm.2.2,hm'.2.1,ho i hi,(lt_min_iff.mp hd).1]
    refine lt_of_le_of_ne (min_le_min hv.le le_rfl) ?_
    intro h'
    have hh := sign_gap hs i
    rw [←hval i (by omega),←hval (i+1) hi,h',sub_self,abs_zero] at hh
    norm_num at hh
  refine ⟨fun i => min (t i) l,fun i hi =>
    ⟨le_min (ht' i hi).1.1.1 hl,min_le_right _ _⟩,?_,hval⟩
  intro i hi j hj hij
  induction j,hij using Nat.le_induction with
  | base => exact hstep i hj
  | succ j _ ih => exact (ih (by omega)).trans (hstep j hj)

theorem contact_bound (hf : Continuous F) (L : ℝ) :
    ∃ M : ℕ, ∀ s : ℝ, |s| = 1 → ∀ m : ℕ, Contacts F L s m → m ≤ M := by
  obtain ⟨δ,hδ,sep⟩ := separated hf L
  obtain ⟨M,hM⟩ := exists_nat_gt (L/δ)
  rw [div_lt_iff₀ hδ] at hM
  refine ⟨M,?_⟩
  intro s hs m h
  obtain ⟨Y,hm,ho,hv⟩ := h
  have hu (i : ℕ) (hi : i < m) : i*δ ≤ Y i := by
    induction i with
    | zero => simpa using (hm 0 hi).1
    | succ i ih =>
      have hh := sep _ (hm i (by omega)) _ (hm (i+1) hi) (by rw [hv _ (by omega),hv _ hi,sign_gap hs])
      rw [abs_of_nonpos (sub_nonpos.mpr (ho _ (by omega) _ hi (by omega)).le)] at hh
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  by_contra! h'
  exact hM.not_ge ((hu M h').trans (hm M h').2)

#print axioms transfer
#print axioms contact_bound
end KiwiLean.R411.Collar
