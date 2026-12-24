import KiwiLean.R191.HullSigns

/-! # Independent blocks and a rare-patch occupancy event

For an old sample to contain a prescribed deep point in its hull, it
suffices for any one block of d+1 independent points to do so. For a
small patch and a forbidden cap, instead sum the disjoint events in
which precisely a specified set of d+1 labels witnesses hull membership.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal Classical

noncomputable section
namespace KiwiLean.R191

section Block

variable {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

def sampleBlocks (I : Finset ι) (G : Set (I → E)) (H : Set ({i // i ∉ I} → E)) :
    Set (ι → E) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => E) (fun i => i ∈ I)) ⁻¹' (G ×ˢ H)

omit [Fintype ι] in
theorem mem_sampleBlocks (I : Finset ι) (G : Set (I → E)) (H : Set ({i // i ∉ I} → E))
    (u : ι → E) : u ∈ sampleBlocks I G H ↔
      (fun i : I => u i) ∈ G ∧ (fun i : {i // i ∉ I} => u i) ∈ H := by
  rw [sampleBlocks, MeasurableEquiv.piEquivPiSubtypeProd_apply]
  rfl

omit [Fintype ι] in
theorem measurableSet_sampleBlocks (I : Finset ι) {G : Set (I → E)}
    {H : Set ({i // i ∉ I} → E)} (hG : MeasurableSet G) (hH : MeasurableSet H) :
    MeasurableSet (sampleBlocks I G H) :=
  (hG.prod hH).preimage (MeasurableEquiv.measurable _)

theorem measureReal_sampleBlocks (ν : Measure E) [SigmaFinite ν] (I : Finset ι)
    {G : Set (I → E)} {H : Set ({i // i ∉ I} → E)}
    (hG : MeasurableSet G) (hH : MeasurableSet H) :
    (Measure.pi (fun _ : ι => ν)).real (sampleBlocks I G H) =
      (Measure.pi (fun _ : I => ν)).real G *
        (Measure.pi (fun _ : {i // i ∉ I} => ν)).real H := by
  unfold sampleBlocks
  rw [(measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (fun i => i ∈ I)).measureReal_preimage
    (hG.prod hH).nullMeasurableSet]
  simp only [Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
  congr 5; apply Subsingleton.elim

end Block

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K D : Set E} {ι : Type*} [Fintype ι]

theorem macbeath_hit_probability (y : E) (hD : IsCompact D) (hsub : D ⊆ K)
    (hd : finrank ℝ E < Fintype.card ι) :
    (μ.real (macbeath D y) / 2) ^ Fintype.card ι ≤
      (Measure.pi (fun _ : ι => μ.restrict K)).real
        (hullHit y ι ∩ univ.pi fun _ => macbeath D y) := by
  have hm := (measurableSet_hullHit y ι).inter (MeasurableSet.univ_pi
    (fun _ : ι => (isCompact_macbeath hD y).measurableSet))
  have hs : hullHit y ι ∩ univ.pi (fun _ => macbeath D y) ⊆ univ.pi (fun _ => K) :=
    fun _ hu i hi => hsub (hu.2 i hi).1
  have he := Measure.restrict_pi_pi (fun _ : ι => μ) (fun _ => K)
  rw [← he, measureReal_restrict_apply hm, inter_eq_left.mpr hs, div_pow,
    div_le_iff₀ (by positivity), mul_comm]
  exact macbeath_power_le_hullHit μ y hD hd

/-- Split off one block at a time; the remaining type of labels can be arbitrary. -/
theorem hullMiss_blocks (ν : Measure E) [IsProbabilityMeasure ν] (y : E)
    {m : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hblock : ∀ (ι : Type) [Fintype ι], Fintype.card ι = m →
      (Measure.pi (fun _ : ι => ν)).real (hullHit y ι)ᶜ ≤ q)
    (k : ℕ) (ι : Type) [Fintype ι] (hk : k * m ≤ Fintype.card ι) :
    (Measure.pi (fun _ : ι => ν)).real (hullHit y ι)ᶜ ≤ q^k := by
  induction k generalizing ι with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨I,_,hi⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := m) (by rw [Finset.card_univ]; omega)
    have hI : Fintype.card I = m := (Fintype.card_coe _).trans hi
    have hJ : k * m ≤ Fintype.card {i // i ∉ I} := by
      rw [Fintype.card_subtype_compl (fun i => i ∈ I)]
      omega
    let B := sampleBlocks I (hullHit y I)ᶜ (hullHit y {i // i ∉ I})ᶜ
    have hs : (hullHit y ι)ᶜ ⊆ B := by
      intro u hu
      rw [show B = _ from rfl,mem_sampleBlocks]
      constructor
      · intro hh
        exact hu (convexHull_mono (range_comp_subset_range (fun i : I => (i : ι)) u) hh)
      · intro hh
        exact hu (convexHull_mono
          (range_comp_subset_range (fun i : {i // i ∉ I} => (i : ι)) u) hh)
    refine (measureReal_mono hs).trans ?_
    unfold B
    rw [measureReal_sampleBlocks ν I (measurableSet_hullHit y _).compl
      (measurableSet_hullHit y _).compl, pow_succ']
    exact mul_le_mul (hblock I hI) (ih _ hJ) measureReal_nonneg hq

/-- A fixed fraction of the body has an exponentially small miss probability. -/
theorem hullMiss_symCore (hK : IsCompact K) (hvol : μ K = 1) {y : E}
    (hy : y ∈ symCore μ K) (n : ℕ) :
    (iid (μ.restrict K) n).real (hullHit y (Fin n))ᶜ ≤
      (1 - (coreFraction (finrank ℝ E) / 2) ^ (finrank ℝ E + 1)) ^
        (n / (finrank ℝ E + 1)) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  let d := finrank ℝ E
  let p := (coreFraction d / 2) ^ (d+1)
  have hlo (ι : Type) [Fintype ι] (hi : Fintype.card ι = d+1) :
      p ≤ (Measure.pi (fun _ : ι => μ.restrict K)).real (hullHit y ι) := by
    have hM : coreFraction d ≤ μ.real (macbeath K y) := by
      simpa [Measure.real,hvol,d] using hy.2
    have h : p ≤ (μ.real (macbeath K y) / 2) ^ Fintype.card ι := by
      rw [hi]
      exact pow_le_pow_left₀ (div_nonneg (coreFraction_pos _).le (by norm_num))
        (div_le_div_of_nonneg_right hM (by norm_num)) _
    exact h.trans ((macbeath_hit_probability μ y hK (Subset.refl _)
        (show finrank ℝ E < Fintype.card ι by rw [hi]; exact Nat.lt_succ_self _)).trans
      (measureReal_mono inter_subset_left))
  have hq : 0 ≤ 1 - p :=
    sub_nonneg.mpr ((hlo (Fin (d+1)) (Fintype.card_fin _)).trans measureReal_le_one)
  apply hullMiss_blocks (μ.restrict K) y (m := d+1) hq
  · intro ι _ hi
    rw [measureReal_compl (measurableSet_hullHit _ _)]
    exact sub_le_sub measureReal_le_one (hlo ι hi)
  · rw [Fintype.card_fin]
    exact Nat.div_mul_le_self _ _

/-- One successful block, with *all* other labels confined to a disjoint region. -/
theorem hullHit_with_avoidance (hvol : μ K = 1) (y : E) (hD : IsCompact D) (hDK : D ⊆ K)
    {A T : Set E} (hT : MeasurableSet T) (hTK : T ⊆ K) (hTD : Disjoint T D)
    (hTA : Disjoint T A) (hDA : Disjoint D A) (n m : ℕ) (hd : finrank ℝ E < m) :
    (n.choose m : ℝ) * (μ.real (macbeath D y) / 2)^m * μ.real T^(n-m) ≤
      (iid (μ.restrict K) n).real (hullHit y (Fin n) ∩ univ.pi fun _ => Aᶜ) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  let U := (Finset.univ : Finset (Fin n)).powersetCard m
  let M := macbeath D y
  let B (I : Finset (Fin n)) :=
    sampleBlocks I (hullHit y I ∩ univ.pi fun _ => M) (univ.pi fun _ => T)
  have hM : MeasurableSet M := (isCompact_macbeath hD y).measurableSet
  have hB (I) : MeasurableSet (B I) :=
    measurableSet_sampleBlocks _ ((measurableSet_hullHit _ _).inter
      (MeasurableSet.univ_pi fun _ => hM)) (MeasurableSet.univ_pi fun _ => hT)
  have hlabel {I : Finset (Fin n)} {u : Fin n → E} (hu : u ∈ B I) (i : Fin n) :
      i ∈ I ↔ u i ∈ D := by
    unfold B at hu
    rw [mem_sampleBlocks] at hu
    constructor
    · intro hi
      exact (hu.1.2 ⟨i,hi⟩ trivial).1
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp hTD (hu.2 ⟨i,hn⟩ trivial) hi
  have hp : (↑U : Set (Finset (Fin n))).PairwiseDisjoint B := by
    intro I _ J _ hIJ
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact hIJ (Finset.ext fun i => (hlabel hu i).trans (hlabel hv i).symm)
  have hs : (⋃ I ∈ U, B I) ⊆ hullHit y (Fin n) ∩ univ.pi (fun _ => Aᶜ) := by
    intro u hu
    obtain ⟨I,_,hu⟩ := mem_iUnion₂.mp hu
    unfold B at hu
    rw [mem_sampleBlocks] at hu
    refine ⟨convexHull_mono (range_comp_subset_range (fun i : I => (i : Fin n)) u) hu.1.1,?_⟩
    intro i _ ha
    by_cases hi : i ∈ I
    · exact Set.disjoint_left.mp hDA (hu.1.2 ⟨i,hi⟩ trivial).1 ha
    · exact Set.disjoint_left.mp hTA (hu.2 ⟨i,hi⟩ trivial) ha
  have hb (I) (hI : I ∈ U) :
      (μ.real M / 2)^m * μ.real T^(n-m) ≤ (iid (μ.restrict K) n).real (B I) := by
    have hi : Fintype.card I = m := (Fintype.card_coe I).trans (Finset.mem_powersetCard.mp hI).2
    have hj : Fintype.card {i // i ∉ I} = n-m := by
      rw [Fintype.card_subtype_compl (fun i => i ∈ I),Fintype.card_fin]
      exact congrArg (fun z => n-z) hi
    unfold B iid
    rw [measureReal_sampleBlocks _ I
      ((measurableSet_hullHit _ _).inter (MeasurableSet.univ_pi fun _ => hM))
      (MeasurableSet.univ_pi fun _ => hT), measureReal_pi_const,
      measureReal_restrict_apply hT,inter_eq_left.mpr hTK]
    apply mul_le_mul _ _ (pow_nonneg measureReal_nonneg _) measureReal_nonneg
    · rw [← hi]
      exact macbeath_hit_probability μ y hD hDK (hd.trans_eq hi.symm)
    · apply le_of_eq
      apply congrArg (fun z : ℕ => μ.real T ^ z)
      exact hj.symm
  refine le_trans ?_ (measureReal_mono hs)
  rw [measureReal_biUnion_finset hp (fun I _ => hB I)]
  refine le_trans ?_ (Finset.sum_le_sum hb)
  simp [U,Finset.card_powersetCard,M,mul_assoc]

end KiwiLean.R191
end
