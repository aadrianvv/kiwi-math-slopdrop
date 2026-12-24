import KiwiLean.R191.FaceShellChange

/-!
# R191 §5: regularity of the geometric face count on all samples

We index each exposed face by the *full* set of labels lying on it.
This makes the map bijective even when points coincide or the sample is
not in general position. Exact support is a locally closed projection
with sigma-compact witnesses. The rank condition is Borel by persistence
of a spanning affinely independent subfamily.
-/

set_option autoImplicit false
open MeasureTheory Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- An exposing slack with prescribed exact zero labels. -/
def tightLabels (I : Finset (Fin n)) (y : Fin n → E) : Prop :=
  ∃ p : CutParams E, (∀ j ∈ I, p.1 (y j) = p.2) ∧ (∀ j ∉ I, p.1 (y j) < p.2)

/-- The label subset must be nonempty and have the desired affine rank. -/
def isFaceLabel (i : ℕ) (I : Finset (Fin n)) (y : Fin n → E) : Prop :=
  I.Nonempty ∧ tightLabels I y ∧ finrank ℝ (vectorSpan ℝ (y '' ↑I)) = i

noncomputable def faceLabels (i : ℕ) (y : Fin n → E) : Finset (Finset (Fin n)) :=
  univ.filter fun I => isFaceLabel i I y

theorem mem_faceLabels {i : ℕ} {I : Finset (Fin n)} {y : Fin n → E} :
    I ∈ faceLabels i y ↔ isFaceLabel i I y := by
  simp [faceLabels]

/-- Obtain a spanning affinely independent subfamily of the original labels.
It will remain independent under small perturbations, though it need not
remain spanning. -/
private theorem independent_labels (y : Fin n → E) (I : Finset (Fin n)) (hn : I.Nonempty) :
    ∃ (T : Set E) (_ : T.Finite) (_ : T.Nonempty) (j : T → Fin n),
      (∀ a, j a ∈ I) ∧ (∀ a, y (j a) = (a : E)) ∧ affineSpan ℝ T = affineSpan ℝ (y '' ↑I) ∧
      AffineIndependent ℝ (fun a : T => (a : E)) := by
  obtain ⟨T,ht,he,hi⟩ := exists_affineIndependent ℝ E (y '' ↑I)
  have hfin := (I.finite_toSet.image y).subset ht
  have htne : T.Nonempty := by
    rw [← affineSpan_nonempty ℝ,he,affineSpan_nonempty,Set.image_nonempty,coe_nonempty]
    exact hn
  have h (a : T) : ∃ k ∈ I, y k = (a : E) := ht a.property
  choose j hj hj' using h
  exact ⟨T,hfin,htne,j,hj,hj',he,hi⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem coe_range (T : Set E) : Set.range (fun a : T => (a : E)) = T := by
  ext z
  exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩


/-- Lower bounds on the rank of a nonempty subfamily are open conditions. -/
theorem isOpen_label_rank_ge (I : Finset (Fin n)) (hn : I.Nonempty) (i : ℕ) :
    IsOpen {y : Fin n → E | i ≤ finrank ℝ (vectorSpan ℝ (y '' ↑I))} := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨T,hfin,htne,j,hj,he,hspan,hi⟩ := independent_labels y I hn
  let : Fintype T := hfin.fintype
  have : Nonempty T := htne.to_subtype
  let U := {z : Fin n → E | AffineIndependent ℝ (fun a : T => z (j a))}
  have ho : IsOpen U := isOpen_setOfPred_affineIndependent.preimage
    (show Continuous (fun z : Fin n → E => fun a : T => z (j a)) from
      continuous_pi fun a => continuous_apply (j a))
  have hyu : y ∈ U := by
    unfold U
    simp only [Set.mem_ofPred_eq,he]
    exact hi
  refine ⟨U,?_,ho,hyu⟩
  intro z hz
  change AffineIndependent ℝ (fun a : T => z (j a)) at hz
  have hr := hi.finrank_vectorSpan_add_one
  rw [coe_range, ← direction_affineSpan, hspan, direction_affineSpan] at hr
  have hsub : Set.range (fun a : T => z (j a)) ⊆ z '' ↑I := by
    rintro _ ⟨a,rfl⟩
    exact ⟨j a,hj a,rfl⟩
  have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have heq := hz.finrank_vectorSpan_add_one
  exact le_trans hy (le_trans (Nat.add_right_cancel (hr.trans heq.symm)).le hle)

section Measurability
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_tightLabels (I : Finset (Fin n)) :
    MeasurableSet {y : Fin n → E | tightLabels I y} := by
  let X := (Fin n → E) × CutParams E
  let A : Set X := {z | ∀ j ∈ I, z.2.1 (z.1 j) = z.2.2}
  let B : Set X := {z | ∀ j ∉ I, z.2.1 (z.1 j) < z.2.2}
  have hv (j : Fin n) : Continuous (fun z : X => z.2.1 (z.1 j)) :=
    continuous_snd.fst.clm_apply ((continuous_apply j).comp continuous_fst)
  have ha : IsClosed A := by
    unfold A
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hv j) continuous_snd.snd
  have hb : IsOpen B := by
    unfold B
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (hv j) continuous_snd.snd
  have he : {y : Fin n → E | tightLabels I y} = Prod.fst '' (A ∩ B) := by
    ext y
    constructor
    · rintro ⟨p,hp,hp'⟩
      exact ⟨(y,p),⟨hp,hp'⟩,rfl⟩
    · rintro ⟨⟨y,p⟩,⟨hp,hp'⟩,rfl⟩
      exact ⟨p,hp,hp'⟩
  let := (ha.isLocallyClosed.inter hb.isLocallyClosed).locallyCompactSpace
  have hs := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace (A ∩ B : Set X))
  obtain ⟨T,hT,heq⟩ := hs.image continuous_fst
  rw [he,← heq]
  exact MeasurableSet.iUnion fun j => (hT j).measurableSet

theorem measurableSet_isFaceLabel (i : ℕ) (I : Finset (Fin n)) :
    MeasurableSet {y : Fin n → E | isFaceLabel i I y} := by
  by_cases hn : I.Nonempty
  · have he : {y : Fin n → E | isFaceLabel i I y} =
        {y | tightLabels I y} ∩ ({y | i ≤ finrank ℝ (vectorSpan ℝ (y '' ↑I))} \
          {y | i+1 ≤ finrank ℝ (vectorSpan ℝ (y '' ↑I))}) := by
      ext y
      simp only [isFaceLabel,hn,true_and,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_sdiff]
      exact and_congr_right fun _ => by omega
    rw [he]
    exact (measurableSet_tightLabels I).inter
      ((isOpen_label_rank_ge I hn i).measurableSet.diff (isOpen_label_rank_ge I hn (i+1)).measurableSet)
  · simp [isFaceLabel,hn]

end Measurability

private theorem tightLabels_exposes {I : Finset (Fin n)} {y : Fin n → E}
    (ht : tightLabels I y) :
    ∃ u, ExposesOn (univ.image y) (I.image y) u ∧ ∀ j, u (y j) = 0 ↔ j ∈ I := by
  obtain ⟨p,hp,hp'⟩ := ht
  have he (j : Fin n) : cutExcess p (y j) = 0 ↔ j ∈ I := by
    rw [cutExcess_apply,sub_eq_zero]
    exact ⟨fun h => by_contra fun hn => (hp' j hn).ne h,hp j⟩
  refine ⟨cutExcess p,⟨?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    by_cases hj : j ∈ I
    · exact ((he j).mpr hj).le
    · exact sub_nonpos.mpr (hp' j hj).le
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    refine ⟨fun h => mem_image.mpr ⟨j,(he j).mp h,rfl⟩,?_⟩
    intro ht
    obtain ⟨k,hk,hkj⟩ := mem_image.mp ht
    rw [← hkj]
    exact (he k).mpr hk

private theorem label_recover {I : Finset (Fin n)} {y : Fin n → E}
    (ht : tightLabels I y) (j : Fin n) :
    y j ∈ convexHull ℝ (y '' ↑I) ↔ j ∈ I := by
  obtain ⟨u,hu,he⟩ := tightLabels_exposes ht
  have hsub : I.image y ⊆ univ.image y := image_subset_image (subset_univ _)
  rw [← coe_image,hu.tight_hull hsub]
  exact ⟨fun h => (he j).mp h.2,fun hj =>
    ⟨subset_convexHull ℝ _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩),(he j).mpr hj⟩⟩

private theorem label_rank_hull (A : Set E) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ A)) = finrank ℝ (vectorSpan ℝ A) := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

variable [FiniteDimensional ℝ E]

/-- Every exposed hull face determines its full set of labels, including
all copies of any repeated sample point. -/
theorem exposedFaces_eq_labels (i : ℕ) (y : Fin n → E) :
    exposedFaces (convexHull ℝ (Set.range y)) i =
      (fun I : Finset (Fin n) => convexHull ℝ (y '' ↑I)) '' (↑(faceLabels i y) : Set _) := by
  have hrange : (↑(univ.image y) : Set E) = Set.range y := by simp
  rw [← hrange]
  ext F
  constructor
  · rintro ⟨hn,hf,hr⟩
    obtain ⟨A,ha,⟨u,hu⟩,hF⟩ := exposed_has_support hn hf
    let I := univ.filter fun k => y k ∈ A
    have hm (k : Fin n) : k ∈ I ↔ y k ∈ A := by simp [I]
    have hi : y '' ↑I = (↑A : Set E) := by
      ext z
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact (hm j).mp hj
      · intro hz
        obtain ⟨k,_,rfl⟩ := mem_image.mp (ha hz)
        exact ⟨k,(hm k).mpr hz,rfl⟩
    have hne : I.Nonempty := by
      rw [← coe_nonempty, ← Set.image_nonempty (f := y),hi,← convexHull_nonempty_iff (𝕜 := ℝ),hF]
      exact hn
    have hdim : finrank ℝ (vectorSpan ℝ (y '' ↑I)) = i := by
      rwa [hi,← label_rank_hull,hF]
    refine ⟨I,mem_faceLabels.mpr ⟨hne,?_,hdim⟩,by change convexHull ℝ (y '' ↑I) = F; rw [hi,hF]⟩
    have he (k : Fin n) : u (y k) = u.linear (y k) + u 0 := congrFun u.decomp (y k)
    have hk (k : Fin n) : y k ∈ univ.image y := mem_image.mpr ⟨k,mem_univ _,rfl⟩
    refine ⟨(u.linear.toContinuousLinearMap,-u 0),?_,?_⟩
    · intro k h
      change u.linear (y k) = -u 0
      linarith [(hu.2 _ (hk k)).mpr ((hm k).mp h),he k]
    · intro k h
      change u.linear (y k) < -u 0
      have hlt : u (y k) < 0 := (hu.1 _ (hk k)).lt_of_ne
        (fun hzero => h ((hm k).mpr ((hu.2 _ (hk k)).mp hzero)))
      linarith [he k]
  · rintro ⟨I,hI,rfl⟩
    obtain ⟨hn,ht,hr⟩ := mem_faceLabels.mp hI
    obtain ⟨u,hu,_⟩ := tightLabels_exposes ht
    refine ⟨convexHull_nonempty_iff.mpr (Set.image_nonempty.mpr (coe_nonempty.mpr hn)),?_,?_⟩
    · change IsExposed ℝ _ (convexHull ℝ (y '' ↑I))
      rw [← coe_image]
      exact hu.isExposed (image_subset_image (subset_univ _))
    · rwa [label_rank_hull]

theorem hullFaceCount_eq_labels (i : ℕ) (y : Fin n → E) :
    hullFaceCount i (Set.range y) = (faceLabels i y).card := by
  have hinj : Set.InjOn (fun I : Finset (Fin n) => convexHull ℝ (y '' ↑I))
      (↑(faceLabels i y) : Set _) := by
    intro I hI J hJ he
    change convexHull ℝ (y '' ↑I) = convexHull ℝ (y '' ↑J) at he
    ext j
    rw [← label_recover (mem_faceLabels.mp hI).2.1, ← label_recover (mem_faceLabels.mp hJ).2.1, he]
  rw [hullFaceCount, exposedFaces_eq_labels, hinj.ncard_image, Set.ncard_coe_finset]

/-- A deterministic bound, already enough at any fixed n for deletion.
A polynomial bound is supplied separately for random sample size. -/
theorem hullFaceCount_le_two_pow (i : ℕ) (y : Fin n → E) :
    |hullFaceCount i (Set.range y)| ≤ (2:ℝ)^n := by
  rw [hullFaceCount_eq_labels, abs_of_nonneg (by positivity)]
  have h := card_le_univ (faceLabels i y)
  rw [Fintype.card_finset,Fintype.card_fin] at h
  exact_mod_cast h

variable [MeasurableSpace E] [BorelSpace E]

/-- Regularity for every sample size and face index. No almost-everywhere
replacement is needed, even for an empty or lower-dimensional sample. -/
theorem regular_hullFaceCount (i n : ℕ) : Regular (hullFaceCount (E := E) i) n := by
  constructor
  · have eq : sample (hullFaceCount (E := E) i) n = fun y =>
        ∑ I : Finset (Fin n), if isFaceLabel i I y then (1:ℝ) else 0 := by
      funext y
      rw [sample,hullFaceCount_eq_labels,Finset.sum_boole]
      rfl
    rw [eq]
    exact univ.measurable_sum fun I _ =>
      Measurable.ite (measurableSet_isFaceLabel i I) measurable_const measurable_const
  · exact ⟨(2:ℝ)^n, fun y => by rw [Real.norm_eq_abs]; exact hullFaceCount_le_two_pow i y⟩

end KiwiLean.R191
