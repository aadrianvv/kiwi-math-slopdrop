import KiwiLean.S0003.PathCoverage

/-! A rational test for the infimum of coverage times. We include
the empty case explicitly because the real infimum of the empty set
is zero in Lean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory

variable {M Ω : Type*} [PseudoMetricSpace M] [CompactSpace M] [MeasurableSpace Ω]
  {X : Ω → C(ℝ,M)}

private lemma measurable_constant_event (p : Prop) : MeasurableSet { _w : Ω | p } := by
  by_cases e : p <;> simp [e]

lemma measurable_before (h : Measurable X) (r : ℝ) (strict : Bool) (t : ℝ) :
    MeasurableSet {w | ∃ u ∈ times (fun w => ⇑(X w)) r strict w, u < t} := by
  let V (q : ℚ) := covered (fun w => ⇑(X w)) q r strict ∩ { _w : Ω | 0 ≤ (q:ℝ) ∧ (q:ℝ) < t }
  have eq : {w | ∃ u ∈ times (fun w => ⇑(X w)) r strict w, u < t} = ⋃ q, V q := by
    ext w
    constructor
    · rintro ⟨u,hu,lt⟩
      obtain ⟨q,left,right⟩ := exists_rat_btwn lt
      have e := from_cover hu.1 hu.2 (q:ℝ) left
      exact mem_iUnion.mpr ⟨q,e.1,e.2,right⟩
    intro e
    obtain ⟨q,hq⟩ := mem_iUnion.mp e
    exact ⟨q,⟨hq.2.1,hq.1⟩,hq.2.2⟩
  rw [eq]
  exact MeasurableSet.iUnion fun q => (measurable_covered h q r strict).inter
    (measurable_constant_event _)

lemma measurable_cover_time (h : Measurable X) (r : ℝ) (strict : Bool) :
    Measurable (fun w => sInf (times (fun w => ⇑(X w)) r strict w)) := by
  let S := times (fun w => ⇑(X w)) r strict
  have H : MeasurableSet {w | (S w).Nonempty} := by
    have e : {w | (S w).Nonempty} = ⋃ n : ℕ, {w | ∃ u ∈ S w, u < (n:ℝ)} := by
      ext w
      constructor
      · rintro ⟨u,hu⟩
        obtain ⟨n,hn⟩ := exists_nat_gt u
        exact mem_iUnion.mpr ⟨n,u,hu,hn⟩
      intro hw
      obtain ⟨_,u,hu,_⟩ := mem_iUnion.mp hw
      exact ⟨u,hu⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => measurable_before h r strict n
  apply measurable_of_Iio
  intro t
  have E : (fun w => sInf (S w)) ⁻¹' Iio t = {w | ∃ u ∈ S w, u < t} ∪
      ({w | (S w).Nonempty}ᶜ ∩ { _w : Ω | 0 < t }) := by
    ext w
    change sInf (S w) < t ↔ (∃ u ∈ S w, u < t) ∨ (¬(S w).Nonempty ∧ 0 < t)
    by_cases hw : (S w).Nonempty
    · simp only [hw, not_true_eq_false, false_and, or_false]
      refine ⟨exists_lt_of_csInf_lt hw,?_⟩
      rintro ⟨u,hu,lt⟩
      exact (csInf_le ⟨0,fun _ e => e.1⟩ hu).trans_lt lt
    simp [not_nonempty_iff_eq_empty.mp hw, Real.sInf_empty]
  rw [E]
  exact (measurable_before h r strict t).union (H.compl.inter (measurable_constant_event _))

theorem measurable_fluctuation (h : Measurable X) (r a A : ℝ) (d : ℕ) (strict : Bool) :
    Measurable (fluctuation d A (fun w => ⇑(X w)) r a strict) :=
  (measurable_const.mul (measurable_cover_time h r strict)).sub measurable_const

end KiwiLean.S0003
