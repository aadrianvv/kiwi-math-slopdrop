import KiwiLean.R404.BlockDetour

/-! A block that can change the crossing of a square is controlled by
the sum of smaller block pivotal probabilities covering a surrounding
annulus and its interior. All probabilities use the same site bias. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal Block
open scoped Classical

variable {W : Set Site}

private theorem agree_refill (B : Set Site) (x y : W → Bool) :
    EqOn (fillBits W x) (fillBits W (refill (Subtype.val ⁻¹' B) x y)) Bᶜ := by
  intro i hi
  have h : i ∉ B := hi
  by_cases hw : i ∈ W <;> simp [fillBits,hw,refill,h]

private theorem on_refill (B : Set Site) (bw : B ⊆ W) (x y : W → Bool) :
    EqOn (fillBits W y) (fillBits W (refill (Subtype.val ⁻¹' B) x y)) B := by
  intro i hi
  simp [fillBits,bw hi,refill,hi]

private theorem fill_mono {x y : W → Bool} (h : colorBelow x y) :
    colorBelow (fillBits W x) (fillBits W y) := by
  intro i
  by_cases hw : i ∈ W
  · simpa only [fillBits,dite_eq_left hw] using h ⟨i,hw⟩
  simp [fillBits,hw]

theorem circuit_cover {n t : ℕ} {z : Site} (p : Icc (0:ℝ) 1) (inner : innerBlock n z t)
    (ht : 20 ≤ t) {c : ℝ} (white : c ≤ (siteLaw p).real (openSurroundingCircuit z t))
    (black : c ≤ (siteLaw p).real (closedShortcutCircuit z t))
    (I : Finset Site) (D : Site → Set Site) (cover : boxAround z t = ⋃ i ∈ I, D i) :
    c * (siteLaw p).real (blockPivot (horizontalRect 0 0 n n) (boxAround z (t/4))) ≤
      2 * ∑ i ∈ I, (siteLaw p).real (blockPivot (horizontalRect 0 0 n n) (D i)) := by
  let W := axisRectangle 0 0 n n
  let : Fintype W := (axisRectangle_finite 0 0 n n).fintype
  let A := horizontalRect 0 0 n n
  let U := openSurroundingCircuit z t
  let V := closedShortcutCircuit z t
  let F := fun S : Set Site => (Subtype.val ⁻¹' S : Set W)
  have bw : boxAround z t ⊆ W := fun x hx => (inner x hx).1
  have r : ReadsSites W A := rect_reads n n
  have ru : ReadsSites W U := fun _ _ h => readsColors_openSurroundingCircuit z t
    (fun {_} hz => h _ (bw hz.2))
  have rv : ReadsSites W V := by
    unfold V
    rw [closedCircuit_eq_pullback]
    exact fun _ _ h => ru _ _ (fun i hi => congrArg Bool.not (h i hi))
  have e (S : Set Site) : (siteLaw p).real (blockPivot A S) =
      (finiteColorLaw p).real (swing (fillBits W ⁻¹' A) (F S)) := by
    rw [board_price,swing_board r]
  have up : IncreasingColors (fillBits W ⁻¹' U) :=
    fun _ _ h l => openSurroundingCircuit_increasing z t h (fill_mono l)
  have down : DownwardColors (fillBits W ⁻¹' V) := by
    rintro a b ⟨C,h⟩ l
    refine ⟨C,fun i hi => ?_⟩
    exact Bool.eq_false_iff.mpr fun y => Bool.false_ne_true ((h i hi).symm.trans (fill_mono l i y))
  have yes (x y : W → Bool) (hy : y ∈ fillBits W ⁻¹' U)
      (hx : refill (F (boxAround z t)) x y ∈ possible (fillBits W ⁻¹' A) (F (boxAround z (t/4)))) :
      refill (F (boxAround z t)) x y ∈ fillBits W ⁻¹' A := by
    obtain ⟨C,hC⟩ := hy
    obtain ⟨u,hu⟩ := hx
    apply reroute C ht inner (agree_refill (boxAround z (t/4)) _ u).symm _ hu
    exact Or.inl fun i hi => (on_refill _ bw x y (C.boundary_subset_box hi)).symm.trans (hC hi)
  have no (x y : W → Bool) (hy : y ∈ fillBits W ⁻¹' V)
      (hx : refill (F (boxAround z t)) x y ∈ possible (fillBits W ⁻¹' A)ᶜ (F (boxAround z (t/4)))) :
      refill (F (boxAround z t)) x y ∉ fillBits W ⁻¹' A := by
    obtain ⟨C,hC⟩ := hy
    obtain ⟨u,hu⟩ := hx
    intro w
    apply hu
    apply reroute C ht inner (agree_refill (boxAround z (t/4)) _ u) _ w
    exact Or.inr (Set.disjoint_left.mpr fun i hi h =>
      Bool.false_ne_true ((hC i hi).symm.trans ((on_refill _ bw x y (C.boundary_subset_box hi)).trans h)))
  have eq : F (boxAround z t) = ⋃ i ∈ I, F (D i) := by
    rw [cover]
    simp [F,preimage_iUnion]
  rw [← board_event p ru] at white
  rw [← board_event p rv] at black
  have bound := shortcut p (rectRussoEvent_increasing n n) up down white black yes no
  rw [eq] at bound
  change c * (siteLaw p).real (blockPivot A (boxAround z (t/4))) ≤
    2 * ∑ i ∈ I, (siteLaw p).real (blockPivot A (D i))
  simp_rw [e]
  exact bound.trans (mul_le_mul_of_nonneg_left (loss_cover p _ _ _) (by norm_num))

#print axioms circuit_cover
end KiwiLean.R404.Triangular.Nolin.Gates
