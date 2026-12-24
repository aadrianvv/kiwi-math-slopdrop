module

public import KiwiLean.S0689.Section
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Filter Finset Function Topology
open scoped Topology

noncomputable def greedyMap {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (x : Seq A) : Seq A :=
  canonicalGreedySection hp0 hp hM hratio x hε

theorem greedyMap_idempotent {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) :
    greedyMap hp0 hp hM hratio hε (greedyMap hp0 hp hM hratio hε x) =
      greedyMap hp0 hp hM hratio hε x := by
  apply canonicalGreedySection_eq_of_sub_mem_relations hp0 hp hM hratio hε hMε
  exact canonicalGreedySection_sub_mem_relations hp0 hp hM hratio x hε

theorem greedyMap_eq_of_mem_range {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) {x : Seq A}
    (hx : x ∈ Set.range (greedyMap hp0 hp hM hratio hε)) :
    greedyMap hp0 hp hM hratio hε x = x := by
  rcases hx with ⟨y, rfl⟩
  exact greedyMap_idempotent hp0 hp hM hratio hε hMε y

theorem range_greedyMap_eq_setOf {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    Set.range (greedyMap hp0 hp hM hratio hε) =
      {x | greedyMap hp0 hp hM hratio hε x = x} := by
  ext x
  constructor
  · intro hx
    exact greedyMap_eq_of_mem_range hp0 hp hM hratio hε hMε hx
  · intro hx
    exact ⟨x, hx⟩

theorem greedyMap_sub_locally_constant {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Seq A, dist y x < δ →
      greedyMap hp0 hp hM hratio hε y - y = greedyMap hp0 hp hM hratio hε x - x := by
  simpa only [greedyMap] using
    canonicalGreedySection_sub_locally_constant hp0 hp hM hratio hε hMε x

theorem isOpen_range_greedyMap {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    IsOpen (Set.range (greedyMap hp0 hp hM hratio hε)) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨δ, hδ, hlocal⟩ := greedyMap_sub_locally_constant hp0 hp hM hratio hε hMε x
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy' : dist y x < δ := by simpa only [Metric.mem_ball] using hy
  have hfixX := greedyMap_eq_of_mem_range hp0 hp hM hratio hε hMε hx
  have hD := hlocal y hy'
  have hzeroX : greedyMap hp0 hp hM hratio hε x - x = 0 := sub_eq_zero.mpr hfixX
  have hzeroY : greedyMap hp0 hp hM hratio hε y - y = 0 := by rw [hD, hzeroX]
  exact ⟨y, sub_eq_zero.mp hzeroY⟩

theorem isClosed_range_greedyMap {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    IsClosed (Set.range (greedyMap hp0 hp hM hratio hε)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨δ, hδ, hlocal⟩ := greedyMap_sub_locally_constant hp0 hp hM hratio hε hMε x
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyr
  apply hx
  have hy' : dist y x < δ := by simpa only [Metric.mem_ball] using hy
  have hfixY := greedyMap_eq_of_mem_range hp0 hp hM hratio hε hMε hyr
  have hD := hlocal y hy'
  have hzeroY : greedyMap hp0 hp hM hratio hε y - y = 0 := sub_eq_zero.mpr hfixY
  have hzeroX : greedyMap hp0 hp hM hratio hε x - x = 0 := by rw [← hD, hzeroY]
  exact ⟨x, sub_eq_zero.mp hzeroX⟩

theorem isClopen_range_greedyMap {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    IsClopen (Set.range (greedyMap hp0 hp hM hratio hε)) :=
  ⟨isClosed_range_greedyMap hp0 hp hM hratio hε hMε,
    isOpen_range_greedyMap hp0 hp hM hratio hε hMε⟩

theorem greedyMap_eq_of_leftRel {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) {a b : Seq A}
    (h : (QuotientAddGroup.leftRel (relations p A)) a b) :
    greedyMap hp0 hp hM hratio hε a = greedyMap hp0 hp hM hratio hε b := by
  have hmem : b - a ∈ relations p A := by
    have h' := QuotientAddGroup.leftRel_apply.mp h
    simpa only [sub_eq_add_neg, add_comm] using h'
  simpa only [greedyMap] using
    (canonicalGreedySection_eq_of_sub_mem_relations (x := a) (y := b)
      hp0 hp hM hratio hε hMε hmem).symm

noncomputable def greedyRangeLift {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    (Seq A ⧸ relations p A) → Set.range (greedyMap hp0 hp hM hratio hε) :=
  Quotient.lift
    (fun x => ⟨greedyMap hp0 hp hM hratio hε x, Set.mem_range_self x⟩)
    (fun _ _ h => Subtype.ext (greedyMap_eq_of_leftRel hp0 hp hM hratio hε hMε h))

theorem continuous_greedyRangeLift {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    Continuous (greedyRangeLift hp0 hp hM hratio hε hMε) := by
  unfold greedyRangeLift
  apply Continuous.quotient_lift
  apply Continuous.subtype_mk
  exact continuous_canonicalGreedySection hp0 hp hM hratio hε hMε

noncomputable def greedyRangeQuotientHomeomorph {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    Set.range (greedyMap hp0 hp hM hratio hε) ≃ₜ (Seq A ⧸ relations p A) where
  toFun x := (x.val : Seq A ⧸ relations p A)
  invFun q := greedyRangeLift hp0 hp hM hratio hε hMε q
  left_inv x := by
    apply Subtype.ext
    change greedyMap hp0 hp hM hratio hε x.val = x.val
    exact greedyMap_eq_of_mem_range hp0 hp hM hratio hε hMε x.property
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    change ((greedyMap hp0 hp hM hratio hε x : Seq A) : Seq A ⧸ relations p A) =
      (x : Seq A ⧸ relations p A)
    exact quotient_canonicalGreedySection hp0 hp hM hratio x hε
  continuous_toFun := QuotientAddGroup.continuous_mk.comp continuous_subtype_val
  continuous_invFun := continuous_greedyRangeLift hp0 hp hM hratio hε hMε

#print axioms KiwiLean.S0689.Weighted.greedyMap_idempotent
#print axioms KiwiLean.S0689.Weighted.isClopen_range_greedyMap
#print axioms KiwiLean.S0689.Weighted.continuous_greedyRangeLift
#print axioms KiwiLean.S0689.Weighted.greedyRangeQuotientHomeomorph

theorem continuous_seq_coord (A : PositiveWeights) (i : ℕ) :
    Continuous (fun x : Seq A => x.val i) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨A.coeff i, A.pos i, ?_⟩
  intro y hy
  have heq : y.val i = x.val i := eq_of_dist_lt_headWeightBound le_rfl hy
  rw [heq]
  simpa using hε

theorem totallySeparatedSpace_seq (A : PositiveWeights) : TotallySeparatedSpace (Seq A) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have hval : x.val ≠ y.val := fun h => hxy (Seq.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hval
  let U : Set (Seq A) := (fun z : Seq A => z.val i) ⁻¹' {x.val i}
  refine ⟨U, (isClopen_discrete {x.val i}).preimage (continuous_seq_coord A i), ?_, ?_⟩
  · exact Set.mem_singleton _
  · simp only [U, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact Ne.symm hi

theorem totallySeparatedSpace_subtype_of_totallySeparated
    {X : Type*} [TopologicalSpace X] [TotallySeparatedSpace X] (s : Set X) :
    TotallySeparatedSpace s := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨U, hU, hxU, hyU⟩ := exists_isClopen_of_totally_separated hne
  exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, hyU⟩

theorem totallySeparatedSpace_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [TotallySeparatedSpace X] : TotallySeparatedSpace Y := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro y₁ y₂ hy
  have hne : e.symm y₁ ≠ e.symm y₂ := by
    intro h
    apply hy
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, h]
  obtain ⟨U, hU, h₁, h₂⟩ := exists_isClopen_of_totally_separated hne
  refine ⟨e '' U, ⟨e.isClosedMap _ hU.1, e.isOpenMap _ hU.2⟩, ?_, ?_⟩
  · exact ⟨e.symm y₁, h₁, e.apply_symm_apply y₁⟩
  · rw [Set.mem_compl_iff]
    intro hyU
    rw [e.image_eq_preimage_symm] at hyU
    exact h₂ hyU

theorem totallySeparatedSpace_relations_quotient
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    TotallySeparatedSpace (Seq A ⧸ relations p A) := by
  let _ : TotallySeparatedSpace (Seq A) := totallySeparatedSpace_seq A
  let _ : TotallySeparatedSpace (Set.range (greedyMap hp0 hp hM hratio hε)) :=
    totallySeparatedSpace_subtype_of_totallySeparated _
  exact totallySeparatedSpace_of_homeomorph
    (greedyRangeQuotientHomeomorph hp0 hp hM hratio hε hMε)

#print axioms KiwiLean.S0689.Weighted.continuous_seq_coord
#print axioms KiwiLean.S0689.Weighted.totallySeparatedSpace_seq
#print axioms KiwiLean.S0689.Weighted.totallySeparatedSpace_relations_quotient

end

end KiwiLean.S0689.Weighted
