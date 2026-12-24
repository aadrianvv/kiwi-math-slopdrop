import KiwiLean.R404.BlockBoard

/-! The sum of block pivotal probabilities over any cover of the
central half-square is bounded below up to the first failed square.
Only the minority square test at half the outer scale is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal
open OrdinaryArms.RectangleBlock
open scoped Classical

private theorem strips {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ (p : Icc (0:ℝ) 1) (r : ℕ), 0 < r →
      ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) →
      b ≤ (siteLaw p).real (horizontalRect 0 0 (4*r) (2*r)) := by
  obtain ⟨q,qp,rsw⟩ := finite_bernoulli_rsw.positive 2 (by decide) ε ep (by linarith)
  refine ⟨q,qp,?_⟩
  intro p r _ square
  have base : ε ≤ (siteLaw p).real (OrdinaryArms.relaxedHorizontal 0 0 (2*r+2) (2*r+2)) := by
    rwa [relaxed_square_padded]
  have high := rsw p _ (by omega) base
  rw [← core_eq (by omega : 2 ≤ 2*(2*r+2))] at high
  rw [← core_padded]
  exact high.trans ((measureReal_mono (core_subslab (by omega : 2 ≤ 4*r+2)
    le_rfl (by omega) le_rfl)).trans (core_lower_translate p _ _ _ _))

theorem square_block_lower {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ (p : Icc (0:ℝ) 1) (r : ℕ), 0 < r → p ≤ critical →
      NoEarlier ε p (4*r+1) → ∀ (I : Finset Site) (D : Site → Set Site),
      axisRectangle r r (2*r) (2*r) ⊆ ⋃ i ∈ I, D i →
      b ≤ ∑ i ∈ I, (siteLaw p).real (blockPivot (horizontalRect 0 0 (4*r) (4*r)) (D i)) := by
  obtain ⟨q,qp,long⟩ := strips ep eh
  refine ⟨q*q,mul_pos qp qp,?_⟩
  intro p r rp pc guard I D cover
  let W := axisRectangle 0 0 (4*r) (4*r)
  let S := axisRectangle 0 r (4*r) (2*r)
  let T := axisRectangle r 0 (2*r) (4*r)
  let U := horizontalRect 0 r (4*r) (2*r)
  let V := R398.flipColors ⁻¹' verticalRect r 0 (2*r) (4*r)
  have st : S ∩ T ⊆ axisRectangle r r (2*r) (2*r) := by
    rintro z ⟨⟨⟨_,_⟩,a,b⟩,⟨⟨c,d⟩,_,_⟩⟩
    exact ⟨⟨c,d⟩,a,b⟩
  have sw : S ⊆ W := by
    rintro z ⟨a,b,c⟩
    refine ⟨a,?_,?_⟩ <;> omega
  have tw : T ⊆ W := by
    rintro z ⟨⟨a,b⟩,c⟩
    refine ⟨⟨?_,?_⟩,c⟩ <;> omega
  have white : U ⊆ horizontalRect 0 0 (4*r) (4*r) := by
    rintro ω ⟨l,d,hl,hd,w⟩
    exact ⟨l,d,hl,hd,w.mono (inter_subset_inter_right _ sw)⟩
  have black : V ⊆ (horizontalRect 0 0 (4*r) (4*r))ᶜ := by
    rintro ω ⟨l,d,hl,hd,w⟩ ⟨a,b,ha,hb,z⟩
    obtain ⟨k,openWalk,shutWalk⟩ := perpendicular_walks_meet
      (by omega : 0 < 4*r) inter_subset_right (inter_subset_right.trans tw) ha hb hl hd z w
    have yes : ω k = true := openWalk.target_mem.1
    have no : (!ω k) = true := shutWalk.target_mem.1
    simp [yes] at no
  have ur : ReadsSites S U := fun _ _ h => local_horizontalRect _ _ _ _ h
  have vr : ReadsSites T V := fun _ _ h => local_verticalRect _ _ _ _
    (fun {_} hz => congrArg Bool.not (h _ hz))
  have refl : p ≤ unitInterval.symm p := by
    change (p:ℝ) ≤ 1 - (p:ℝ)
    change (p:ℝ) ≤ 1/2 at pc
    linarith
  have test : ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) := by
    by_contra! h
    exact guard (2*r) (by omega) ⟨by omega,by rw [show minority p = p from min_eq_left refl]; exact h.le⟩
  have other := test.trans (siteLaw_real_mono_of_increasing refl
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 (2*r) (2*r))))
  have u : q ≤ (siteLaw p).real U := (long p r rp test).trans (move_horizontal p _ _ _ _)
  have v : q ≤ (siteLaw p).real V := by
    unfold V
    rw [(measurePreserving_flipColors p).measureReal_preimage
      ((local_verticalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)).nullMeasurableSet]
    exact (long _ r rp other).trans (horizontal_to_vertical _ _ _ _ _)
  exact (mul_le_mul u v qp.le measureReal_nonneg).trans
    (physical_cover p I D (axisRectangle_finite ..) (rect_reads _ _) ur vr sw tw white black
      (st.trans cover))

#print axioms square_block_lower
end KiwiLean.R404.Triangular.Nolin.Gates
