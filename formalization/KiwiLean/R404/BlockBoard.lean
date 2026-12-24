import KiwiLean.R404.BlockShortcut
import KiwiLean.R404.LandedFromGates

/-! Block resampling on the actual triangular board. Two perpendicular
strips force different outcomes for the square, so the blocks in their
intersection alone have a positive total probability of being pivotal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal Block
open scoped Classical

def blockPivot (A : Set Config) (B : Set Site) : Set Config :=
  {ω | (∃ ν ∈ A, EqOn ω ν Bᶜ) ∧ ∃ ν ∉ A, EqOn ω ν Bᶜ}

theorem board_price (p : Icc (0:ℝ) 1) {D : Set Site} [Fintype D]
    (E : Set (D → Bool)) :
    (finiteColorLaw p).real E = (siteLaw p).real (readColors D ⁻¹' E) :=
  ((measurePreserving_readColors D p).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem board_event (p : Icc (0:ℝ) 1) {D : Set Site} [Fintype D]
    {A : Set Config} (rd : ReadsSites D A) :
    (finiteColorLaw p).real (fillBits D ⁻¹' A) = (siteLaw p).real A := by
  rw [board_price]
  exact congrArg (siteLaw p).real rd.preimage.symm

theorem swing_board {D : Set Site} {A : Set Config} (rd : ReadsSites D A) (B : Set Site) :
    readColors D ⁻¹' swing (fillBits D ⁻¹' A) (Subtype.val ⁻¹' B) = blockPivot A B := by
  ext ω
  have eq (z : D → Bool) : fillBits D (refill (Subtype.val ⁻¹' B) (readColors D ω) z) ∈ A ↔
      refill B ω (fillBits D z) ∈ A := by
    apply rd
    intro i hi
    simp [refill,fillBits,readColors,hi]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨⟨_,(eq x).mp hx,fun i hi => (ite_eq_right hi).symm⟩,
      ⟨_,mt (eq y).mpr hy,fun i hi => (ite_eq_right hi).symm⟩⟩
  rintro ⟨⟨x,hx,sx⟩,⟨y,hy,sy⟩⟩
  have fill (ν : Config) (h : EqOn ω ν Bᶜ) :
      refill B ω (fillBits D (readColors D ν)) ∈ A ↔ ν ∈ A := by
    apply rd
    intro i hi
    by_cases inside : i ∈ B
    · simp [refill,inside,fillBits,hi,readColors]
    exact (ite_eq_right inside).trans (h inside)
  exact ⟨⟨readColors D x,(eq _).mpr ((fill _ sx).mpr hx)⟩,
    ⟨readColors D y,fun h => hy ((fill _ sy).mp ((eq _).mp h))⟩⟩

theorem physical_cover {ι : Type*} (p : Icc (0:ℝ) 1) (I : Finset ι) (D : ι → Set Site)
    {A U V : Set Config} {W S T : Set Site} (fw : W.Finite)
    (a : ReadsSites W A) (u : ReadsSites S U) (v : ReadsSites T V)
    (hs : S ⊆ W) (ht : T ⊆ W) (yes : U ⊆ A) (no : V ⊆ Aᶜ)
    (common : S ∩ T ⊆ ⋃ i ∈ I, D i) :
    (siteLaw p).real U * (siteLaw p).real V ≤
      ∑ i ∈ I, (siteLaw p).real (blockPivot A (D i)) := by
  let : Fintype W := fw.fintype
  have ur : ReadsSites W U := fun _ _ h => u _ _ (fun i hi => h i (hs hi))
  have vr : ReadsSites W V := fun _ _ h => v _ _ (fun i hi => h i (ht hi))
  rw [← board_event p ur,← board_event p vr]
  have sub : (Subtype.val ⁻¹' S : Set W) ∩ (Subtype.val ⁻¹' T) ⊆
      ⋃ i ∈ I, (Subtype.val ⁻¹' D i : Set W) := by
    intro x h
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (common (a:=x.val) h)
    exact mem_iUnion₂.mpr ⟨i,hi,mem⟩
  refine le_trans (cover_lower p (A:=fillBits W ⁻¹' A) I _ sub ?_ ?_) ?_
  · intro x hx y h
    apply yes
    refine (u _ _ ?_).mp hx
    intro i hi
    simp only [fillBits,dite_eq_left (hs hi)]
    exact h (show (⟨i,hs hi⟩ : W) ∈ Subtype.val ⁻¹' S from hi)
  · intro x hx y h
    apply no
    refine (v _ _ ?_).mp hx
    intro i hi
    simp only [fillBits,dite_eq_left (ht hi)]
    exact h (show (⟨i,ht hi⟩ : W) ∈ Subtype.val ⁻¹' T from hi)
  apply Finset.sum_le_sum
  intro i _
  rw [board_price,swing_board a]

#print axioms physical_cover
end KiwiLean.R404.Triangular.Nolin.Gates
