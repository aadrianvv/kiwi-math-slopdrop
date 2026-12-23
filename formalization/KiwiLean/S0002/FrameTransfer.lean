import KiwiLean.S0002.PhysicalFramePhase

/-! Transport a lower estimate proved on the rational stereographic frame
to the true second variation on **every unoriented physical plane**. The
south pole is handled using the actual normal-sign symmetry. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open StereographicFrame

theorem all_frame_lower_of_chart {lower : ℝ} (H : ∀p q : ℝ,
      lower ≤ qStar (divide (E p q) (D p q)) (divide (G p q) (D p q)) (divide (N p q) (D p q)))
    (e g n : Vec) (he : dot e e=1) (hg : dot g g=1) (hn : dot n n=1)
    (heg : dot e g=0) (hen : dot e n=0) (hgn : dot g n=0) : lower≤qStar e g n := by
  have good (w : Vec) (hw : dot w w=1) (we : dot e w=0) (wg : dot g w=0) (hs : w 2≠ -1) :
      lower≤qStar e g w := by
    let p := w 0/(1+w 2)
    let q := w 1/(1+w 2)
    let e' := divide (E p q) (D p q)
    let g' := divide (G p q) (D p q)
    have h : divide (N p q) (D p q)=w := chart_surjective _ hw hs
    have ⟨_,e1,g1,ne,ng,eg⟩ := normalized_frame p q
    rw [h] at ne ng
    have A := qStar_unoriented_frame e g w e' g' he hg hw heg we wg e1 g1 eg
      ((dot_comm _ w).trans ne) ((dot_comm _ w).trans ng)
    rw [←A,←h];exact H p q
  by_cases hs : n 2≠ -1
  · exact good n hn hen hgn hs
  · rw [←qStar_neg_normal]
    apply good
    · simpa [dot] using hn
    · simp [dot] at hen ⊢;linarith
    · simp [dot] at hgn ⊢;linarith
    · have h : n 2= -1 := not_ne_iff.mp hs
      norm_num [h]

#print axioms all_frame_lower_of_chart
end
end KiwiLean.S0002.PhysicalFourier
