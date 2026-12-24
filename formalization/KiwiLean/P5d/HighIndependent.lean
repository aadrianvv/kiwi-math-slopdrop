import KiwiLean.P5d.HighCover

/-! Disjoint gap intervals factor against each other and against
all score events on the charged run. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n k M L B A : ℕ} {R β : ℝ} {w : Span} {s : Finset ℕ}
    {g : Finset Span} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}
    {D : Set (ℕ → VectorD d)}

theorem gaps_measurable (M : ℕ) (R : ℝ) (g : Finset Span) :
    MeasurableSet (gaps (d := d) M R g) := by
  unfold gaps
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro _
  exact (crosses_local _ _).measurable.preimage (shift_measurable _)

theorem local_gaps (h : WalkIID X μ) (hD : LocalEvent n D)
    (hd : ∀ p ∈ g, offset M p + width M p ≤ k ∨ k+n ≤ offset M p) :
    μ.real (X ⁻¹' (shiftWord k ⁻¹' D) ∩ X ⁻¹' gaps M R g) =
      μ.real (X ⁻¹' D) * μ.real (X ⁻¹' gaps M R g) := by
  let m (i : ℕ) := MeasurableSpace.comap (fun ω ↦ X ω i) inferInstance
  have hm (i : ℕ) : m i ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply i).comp h.measurable).comap_le
  let I := Set.Ico k (k+n)
  have he : IndepSet (X ⁻¹' (shiftWord k ⁻¹' D)) (X ⁻¹' gaps M R g) μ := by
    apply (indep_iSup_of_disjoint hm h.independent.iIndep
      (show Disjoint I Iᶜ from disjoint_compl_right)).indepSet_of_measurableSet
    · let _ : MeasurableSpace Ω := ⨆ i ∈ I, m i
      apply hD.preimage (X := fun ω ↦ shiftWord k (X ω))
      intro i hi
      have hh : k+i ∈ I := ⟨Nat.le_add_right k i,Nat.add_lt_add_left hi _⟩
      exact Measurable.of_comap_le (le_iSup₂_of_le (k+i) hh le_rfl)
    · let _ : MeasurableSpace Ω := ⨆ i ∈ Iᶜ, m i
      simp only [gaps,Set.preimage_iInter]
      apply MeasurableSet.iInter
      intro p
      apply MeasurableSet.iInter
      intro hp
      apply (crosses_local (width M p) R).preimage
        (X := fun ω ↦ shiftWord (offset M p) (X ω))
      intro i hi
      have hh : offset M p + i ∈ Iᶜ := by
        intro hmem
        obtain ⟨h₁,h₂⟩ := hmem
        have := hd p hp
        omega
      exact Measurable.of_comap_le (le_iSup₂_of_le _ hh le_rfl)
  have hf : μ (X ⁻¹' (shiftWord k ⁻¹' D)) = μ (X ⁻¹' D) :=
    (shift_law h k).measure_mem_eq hD.measurable
  have hh := he.measure_inter_eq_mul
  rw [hf] at hh
  exact (congrArg ENNReal.toReal hh).trans ENNReal.toReal_mul

theorem gaps_mass (h : WalkIID X μ) (hg : Jumps L s g)
    (hβ : 0 ≤ β) (hb : ∀ p ∈ g, μ.real (X ⁻¹' crosses (width M p) R) ≤ β) :
    μ.real (X ⁻¹' gaps M R g) ≤ β^g.card := by
  induction g using Finset.induction_on with
  | empty =>
    let _ : IsProbabilityMeasure μ := h.independent.isProbabilityMeasure
    rw [card_empty,pow_zero]
    exact measureReal_le_one
  | @insert p g hne ih =>
    have hh : Jumps L s g := by
      exact ⟨fun i hi ↦ hg.ends _ (mem_insert_of_mem hi),
        fun i hi ↦ hg.large _ (mem_insert_of_mem hi),fun i hi j hj ↦
          hg.separate _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)⟩
    have hl := hg.large p (mem_insert_self _ _)
    have hd (q : Span) (hq : q ∈ g) :
        offset M q + width M q ≤ offset M p ∨ offset M p + width M p ≤ offset M q := by
      have hq' := hh.large _ hq
      rw [width_end (by omega : q.1 < q.2),width_end (by omega : p.1 < p.2)]
      have hs := hg.separate p (mem_insert_self _ _) q (mem_insert_of_mem hq)
        (fun hh' ↦ hne (hh'.symm ▸ hq))
      rcases hs with hs|hs
      · exact Or.inr (Nat.mul_le_mul_right _ (hs.trans (Nat.le_succ _)))
      exact Or.inl (Nat.mul_le_mul_right _ (hs.trans (Nat.le_succ _)))
    have he : gaps (d := d) M R (insert p g) = gap M R p ∩ gaps M R g := by
      ext x
      simp only [mem_gaps,Set.mem_inter_iff,Finset.forall_mem_insert]
    rw [he,Set.preimage_inter,gap,local_gaps h (crosses_local _ _) hd,
      card_insert_of_notMem hne,pow_succ']
    exact mul_le_mul (hb _ (mem_insert_self _ _))
      (ih hh (fun i hi ↦ hb i (mem_insert_of_mem hi))) measureReal_nonneg hβ

theorem safe_gaps (hg : Jumps L s g) (hw : Safe A g w) (M : ℕ) (p : Span) (hp : p ∈ g) :
    offset M p + width M p ≤ w.1*M ∨ w.1*M+length M w ≤ offset M p := by
  have hh := hg.large p hp
  rw [width_end (by omega : p.1 < p.2),length_end hw.1]
  rcases hw.2.2 _ hp with hs|hs
  · exact Or.inl (Nat.mul_le_mul_right _ hs)
  exact Or.inr (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs))

#print axioms gaps_mass
end
end KiwiLean.P5d.High
