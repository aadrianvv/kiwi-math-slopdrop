module

public import KiwiLean.P5a.Lis

/-! Block decomposition and the first-passage bound for the actual LIS of
a walk. No moment or symmetry hypotheses are needed for these estimates. -/
@[expose] public section
namespace KiwiLean.P5a
open ProbabilityTheory MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {n k u : ℕ}

structure IID (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  law : ∀ i j, IdentDistrib (X i) (X j) μ μ

def sample (X : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) : ℝ := X i ω

lemma IID.sample_meas (h : IID X μ) : Measurable (sample X) :=
  Measurable.of_eval h.meas

lemma IID.shift_law (h : IID X μ) (k : ℕ) :
    IdentDistrib (shift k ∘ sample X) (sample X) μ μ :=
  IdentDistrib.pi (X := fun i => X (k+i)) (Y := X)
    (fun i => h.law _ i) (h.indep.precomp (g := (k+·)) (fun _ _ he => Nat.add_left_cancel he)) h.indep

lemma IID.factor (h : IID X μ) {A B : Set (ℕ → ℝ)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hpre : ∀ x y : ℕ → ℝ, (∀ i < k, x i = y i) → (x ∈ A ↔ y ∈ A)) :
    μ.real (sample X ⁻¹' A ∩ (shift k ∘ sample X) ⁻¹' B) =
      μ.real (sample X ⁻¹' A) * μ.real (sample X ⁻¹' B) := by
  let S := Set.Iio k
  let T := Set.Ici k
  let f (x : S → ℝ) (i : ℕ) : ℝ := if hi : i < k then x ⟨i,hi⟩ else 0
  let g (x : T → ℝ) (i : ℕ) : ℝ := x ⟨k+i,Nat.le_add_right k i⟩
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k
    · simpa [f,hi] using (measurable_pi_apply (X := fun _ : S => ℝ) (⟨i,hi⟩ : S))
    · simp [f,hi]
  have hg : Measurable g := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hi := h.indep.indepFun_set S T (Set.disjoint_left.mpr fun i hi hj => (not_lt_of_ge (show k ≤ i from hj)) hi) h.meas
  have he := (hi.comp hf hg).measure_inter_preimage_eq_mul A B ha hb
  have hA : (f ∘ (fun ω (i : S) => X i ω)) ⁻¹' A = sample X ⁻¹' A := by
    ext ω
    exact hpre _ _ (by intro i hi; simp [f,hi,sample])
  rw [hA] at he
  change μ (sample X ⁻¹' A ∩ (shift k ∘ sample X) ⁻¹' B) =
    μ (sample X ⁻¹' A) * μ ((shift k ∘ sample X) ⁻¹' B) at he
  rw [(h.shift_law k).measure_mem_eq hb] at he
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

def reach (n u : ℕ) := {x | u ≤ lis n x}

lemma reach_meas (n u : ℕ) : MeasurableSet (reach n u) :=
  measurableSet_le measurable_const (measurable_lis n)

variable [IsProbabilityMeasure μ]

theorem IID.lower_tail (h : IID X μ) (m u j : ℕ) :
    μ.real (sample X ⁻¹' (reach (j*m) u)ᶜ) ≤ (1 - μ.real (sample X ⁻¹' reach m u))^j := by
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    have hf := h.factor (k := j*m) (reach_meas (j*m) u).compl (reach_meas m u).compl
      (by intro x y he; simp only [reach,Set.mem_compl_iff,Set.mem_ofPred_eq,lis_congr he])
    refine (measureReal_mono ?_).trans (hf.le.trans ?_)
    · intro ω hω
      exact ⟨fun hw => hω (le_trans hw (lis_mono _ (Nat.le_add_right _ _))),
        fun hw => hω (le_trans hw (lis_shift_le _ _ _))⟩
    · refine (mul_le_mul_of_nonneg_right ih measureReal_nonneg).trans_eq ?_
      rw [Set.preimage_compl, measureReal_compl ((reach_meas m u).preimage h.sample_meas),
        probReal_univ]

/-- Stop at the first prefix with u selected positions. The increment
after the last observation of that prefix is independent of the stopping
event, so the rest is bounded by a fresh walk of length n. -/
theorem IID.reach_add (h : IID X μ) (hu : 0 < u) (n v : ℕ) :
    μ.real (sample X ⁻¹' reach n (u+v)) ≤
      μ.real (sample X ⁻¹' reach n u) * μ.real (sample X ⁻¹' reach n v) := by
  let A (k : ℕ) := reach (k+1) u \ reach k u
  let E (k : ℕ) := sample X ⁻¹' A k ∩ (shift (k+1) ∘ sample X) ⁻¹' reach n v
  have step (k : ℕ) : μ.real (E k) =
      (μ.real (sample X ⁻¹' reach (k+1) u) - μ.real (sample X ⁻¹' reach k u)) *
        μ.real (sample X ⁻¹' reach n v) := by
    have hf := h.factor (k := k+1) ((reach_meas (k+1) u).diff (reach_meas k u))
      (reach_meas n v) (by
        intro x y he
        have he' := lis_congr (n := k) (fun i hi => he i (by omega))
        simp only [Set.mem_sdiff,reach,Set.mem_ofPred_eq,lis_congr he,he'])
    refine hf.trans ?_
    have hsub : sample X ⁻¹' reach k u ⊆ sample X ⁻¹' reach (k+1) u :=
      fun _ hw => le_trans hw (lis_mono _ (Nat.le_succ _))
    rw [Set.preimage_sdiff, measureReal_sdiff hsub
      ((reach_meas k u).preimage h.sample_meas) (measure_ne_top μ _)]
  have cover : sample X ⁻¹' reach n (u+v) ⊆ ⋃ k ∈ range n, E k := by
    intro ω hw
    let x := sample X ω
    change u+v ≤ lis n x at hw
    have hex : ∃ k, u ≤ lis k x := ⟨n,by omega⟩
    have hmin := Nat.find_spec hex
    have hn := Nat.find_min' hex (show u ≤ lis n x by omega)
    cases he : Nat.find hex with
    | zero => rw [he,lis_zero] at hmin; omega
    | succ k =>
      rw [he] at hn hmin
      have hlt := Nat.find_min hex (show k < Nat.find hex by omega)
      have hsplit := lis_add_le (k+1) (n-(k+1)) x
      rw [Nat.add_sub_of_le hn] at hsplit
      have := lis_succ_le k x
      refine Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr hn,⟨hmin,hlt⟩,?_⟩
      exact le_trans (by omega : v ≤ lis (n-(k+1)) (shift (k+1) x))
        (lis_mono _ (Nat.sub_le _ _))
  refine (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hz : reach 0 u = ∅ := by ext x; simp [reach,hu.ne']
  simp only [step,← Finset.sum_mul]
  rw [Finset.sum_range_sub (fun i => μ.real (sample X ⁻¹' reach i u)), hz]
  simp

theorem IID.upper_tail (h : IID X μ) (hu : 0 < u) (n j : ℕ) :
    μ.real (sample X ⁻¹' reach n (j*u)) ≤ (μ.real (sample X ⁻¹' reach n u))^j := by
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_succ']
    exact (h.reach_add hu _ _).trans (mul_le_mul_of_nonneg_left ih measureReal_nonneg)

end KiwiLean.P5a
