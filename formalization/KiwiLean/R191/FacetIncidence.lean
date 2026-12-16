import KiwiLean.R191.FaceSupports

/-!
# R191 §5: face changes via affine perturbations

Represent a proper exposed face by its tight sample points, using affine
slacks nonpositive on the sample. In general position every proper face
is simplicial. A lost face, or the old part of a gained face, admits a
support that is nonnegative at x. Tilt it strictly towards x if necessary,
then extend it to a visible facet by successive tight constraints. This
avoids any normal-cone theorem or a choice of adjacent ridges.
-/

set_option autoImplicit false

open Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Tilt a support in an arbitrary direction v vanishing on its current
tight set. Stop at the first new equality if v is positive somewhere. -/
private theorem tilt_to_first_constraint {S A : Finset E} {u v : E →ᵃ[ℝ] ℝ}
    (hu : ExposesOn S A u) (hv : ∀ z ∈ A, v z = 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ S, u z + r * v z ≤ 0) ∧
      ((∃ z ∈ S, 0 < v z) → ∃ z ∈ S, z ∉ A ∧ u z + r * v z = 0) := by
  by_cases hp : ∃ z ∈ S, 0 < v z
  · let T := S.filter fun z => 0 < v z
    have ht : T.Nonempty := by
      obtain ⟨z,hz,hpos⟩ := hp
      exact ⟨z,mem_filter.mpr ⟨hz,hpos⟩⟩
    obtain ⟨w, hw, hmin⟩ := T.exists_min_image (fun z => -u z / v z) ht
    obtain ⟨hws, hwv⟩ := mem_filter.mp hw
    have hwa : w ∉ A := fun h => hwv.ne' (hv w h)
    have hwu : u w < 0 := (hu.1 w hws).lt_of_ne (fun h => hwa ((hu.2 w hws).mp h))
    have hr : 0 < -u w / v w := div_pos (neg_pos.mpr hwu) hwv
    refine ⟨_, hr, ?_, ?_⟩
    · intro z hz
      by_cases hzv : 0 < v z
      · have hb := (le_div_iff₀ hzv).mp (hmin z (mem_filter.mpr ⟨hz,hzv⟩))
        linarith
      · exact add_nonpos (hu.1 z hz) (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hzv))
    · intro _
      exact ⟨w, hws, hwa, by rw [div_mul_cancel₀ _ hwv.ne', add_neg_cancel]⟩
  · refine ⟨1, one_pos, ?_, fun h => (hp h).elim⟩
    intro z hz
    rw [one_mul]
    exact add_nonpos (hu.1 z hz) (not_lt.mp fun h => hp ⟨z,hz,h⟩)

variable [FiniteDimensional ℝ E]

/-- Interpolation with one prescribed value and up to d prescribed zeros. -/
theorem SampleGeneralPosition.tilt {S A : Finset E} {x : E}
    (hg : SampleGeneralPosition S) (hs : finrank ℝ E + 1 ≤ S.card)
    (ha : A ⊆ S) (hsize : A.card ≤ finrank ℝ E) (hx : x ∈ S) (hx' : x ∉ A) :
    ∃ v : E →ᵃ[ℝ] ℝ, v x = 1 ∧ ∀ z ∈ A, v z = 0 := by
  have hsub : insert x A ⊆ S := insert_subset_iff.mpr ⟨hx,ha⟩
  obtain ⟨B,hAB,hBS,hB⟩ := exists_subsuperset_card_eq hsub
    ((card_insert_le x A).trans (Nat.add_le_add_right hsize 1)) hs
  have hi := hg B hBS hB
  have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_coe,hB])
  let b : AffineBasis B ℝ E := ⟨fun y : B => (y : E),hi,ht⟩
  let i : B := ⟨x,hAB (mem_insert_self _ _)⟩
  have hxi : b i = x := rfl
  refine ⟨b.coord i, ?_, ?_⟩
  · rw [← hxi, b.coord_apply_eq]
  intro z hz
  let j : B := ⟨z,hAB (mem_insert_of_mem hz)⟩
  have hne : i ≠ j := by
    intro he
    have hxz : x = z := congrArg Subtype.val he
    exact hx' (hxz.symm ▸ hz)
  have hzj : b j = z := rfl
  rw [← hzj, b.coord_apply_ne hne]

/-- A nonzero affine slack cannot be tight at d+1 sample points. -/
theorem SampleGeneralPosition.card_tight_le {S A : Finset E} {x : E}
    (hg : SampleGeneralPosition S) (ha : A ⊆ S) {u : E →ᵃ[ℝ] ℝ}
    (hu : ∀ z ∈ A, u z = 0) (hx : 0 < u x) : A.card ≤ finrank ℝ E := by
  by_contra! h
  obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq h
  have hi := hg B (hBA.trans ha) hB
  have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_coe,hB])
  have he : u = 0 := by
    refine AffineMap.ext_on ht ?_
    rintro _ ⟨z,rfl⟩
    exact hu _ (hBA z.property)
  exact hx.ne' (congrArg (fun v : E →ᵃ[ℝ] ℝ => v x) he)

omit [FiniteDimensional ℝ E] in
theorem tilt_support {S A : Finset E} {u v : E →ᵃ[ℝ] ℝ}
    (ha : A ⊆ S) (hu : ExposesOn S A u) (hv : ∀ z ∈ A, v z = 0) :
    ∃ (B : Finset E) (r : ℝ), A ⊆ B ∧ B ⊆ S ∧ 0 < r ∧ ExposesOn S B (u + r • v) ∧
      ((∃ z ∈ S, 0 < v z) → A.card < B.card) := by
  obtain ⟨r, hr, hle, hnew⟩ := tilt_to_first_constraint hu hv
  let B := S.filter fun z => u z + r * v z = 0
  have hb : ∀ z ∈ S, u z + r * v z = 0 ↔ z ∈ B := by
    intro z hz
    exact ⟨fun h => mem_filter.mpr ⟨hz,h⟩,fun h => (mem_filter.mp h).2⟩
  have hab : A ⊆ B := by
    intro z hz
    apply (hb _ (ha hz)).mp
    rw [(hu.2 _ (ha hz)).mpr hz, hv z hz, mul_zero, add_zero]
  refine ⟨B,r,hab,filter_subset _ _,hr,⟨hle,hb⟩,?_⟩
  intro hp
  obtain ⟨z,hz,hz',he⟩ := hnew hp
  exact card_lt_card ((ssubset_iff_of_subset hab).mpr ⟨z,(hb _ hz).mp he,hz'⟩)

/-- Rotate any weakly visible support into a strictly visible facet while
keeping all its tight sample points. Includes A=∅, used for a new vertex. -/
theorem exists_visible_extension {S A : Finset E} {x : E} {u : E →ᵃ[ℝ] ℝ}
    (hg : SampleGeneralPosition (insert x S)) (hs : finrank ℝ E ≤ S.card) (hx : x ∉ S)
    (ha : A ⊆ S) (hsize : A.card ≤ finrank ℝ E)
    (hu : ExposesOn S A u) (hux : 0 ≤ u x) :
    ∃ F ∈ visibleSupports S x, A ⊆ F := by
  have hcard : finrank ℝ E + 1 ≤ (insert x S).card := by
    rw [card_insert_of_notMem hx]
    exact Nat.add_le_add_right hs 1
  let candidates := S.powerset.filter fun B => A ⊆ B ∧ ∃ w, ExposesOn S B w ∧ 0 < w x
  have hc : candidates.Nonempty := by
    obtain ⟨v,hvx,hv⟩ := hg.tilt hcard (ha.trans (subset_insert x S))
      hsize (mem_insert_self _ _) (fun h => hx (ha h))
    obtain ⟨B, r, hab, hbs, hr, hb, _⟩ := tilt_support ha hu hv
    refine ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hbs,hab,u + r • v,hb,?_⟩⟩
    change 0 < u x + r * v x
    rw [hvx, mul_one]
    exact add_pos_of_nonneg_of_pos hux hr
  obtain ⟨F,hF,hmax⟩ := candidates.exists_max_image Finset.card hc
  obtain ⟨hfs,haf,w,hw,hwx⟩ := mem_filter.mp hF
  have hfs' := mem_powerset.mp hfs
  have hupper := hg.card_tight_le (hfs'.trans (subset_insert x S))
    (fun z hz => (hw.2 z (hfs' hz)).mpr hz) hwx
  have hlower : finrank ℝ E ≤ F.card := by
    by_contra! hsmall
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (hsmall.trans_le hs)
    have hsub : insert x F ⊆ insert x S :=
      insert_subset_iff.mpr ⟨mem_insert_self _ _,hfs'.trans (subset_insert _ _)⟩
    have hsize' : (insert x F).card ≤ finrank ℝ E :=
      (card_insert_le _ _).trans hsmall
    have hnot : z ∉ insert x F := by
      intro h
      rcases mem_insert.mp h with rfl | hf
      · exact hx hz
      · exact hz' hf
    obtain ⟨v,hvz,hv⟩ := hg.tilt hcard hsub hsize' (mem_insert_of_mem hz) hnot
    have hvx := hv x (mem_insert_self _ _)
    obtain ⟨B,r,hfb,hbs,_,hb,hstrict⟩ :=
      tilt_support hfs' hw (fun y hy => hv y (mem_insert_of_mem hy))
    have hpos : 0 < (w + r • v) x := by
      change 0 < w x + r * v x
      rwa [hvx, mul_zero, add_zero]
    have hcan : B ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr hbs,haf.trans hfb,w + r • v,hb,hpos⟩
    exact (hstrict ⟨z,hz,hvz.symm ▸ one_pos⟩).not_ge (hmax _ hcan)
  exact ⟨F,mem_visibleSupports.mpr ⟨⟨hfs',hupper.antisymm hlower⟩,w,hw,hwx⟩,haf⟩

/-- A lost face is contained in some visible facet: a support strictly
negative at the new point would have persisted. -/
theorem lost_face_subset_visible {S A : Finset E} {x : E} {i : ℕ}
    (hg : SampleGeneralPosition (insert x S)) (hs : finrank ℝ E ≤ S.card) (hx : x ∉ S)
    (hi : i < finrank ℝ E) (ha : A ∈ faceSupports S i) (hl : A ∉ faceSupports (insert x S) i) :
    ∃ F ∈ visibleSupports S x, A ⊆ F := by
  obtain ⟨⟨has,hsize⟩,u,hu⟩ := mem_faceSupports.mp ha
  refine exists_visible_extension hg hs hx has (hsize.le.trans hi) hu ?_
  by_contra! hneg
  apply hl
  refine mem_faceSupports.mpr ⟨⟨has.trans (subset_insert _ _),hsize⟩,u,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hneg.le
    · exact hu.1 z hz
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact iff_of_false hneg.ne (fun h => hx (has h))
    · exact hu.2 z hz

/-- A new face must contain x. Its old vertices are tight for a support
through x; tilting and extending that support finds a visible facet. -/
theorem gained_face_subset_join {S A : Finset E} {x : E} {i : ℕ}
    (hg : SampleGeneralPosition (insert x S)) (hs : finrank ℝ E ≤ S.card) (hx : x ∉ S)
    (hi : i < finrank ℝ E) (ha : A ∈ faceSupports (insert x S) i) (hn : A ∉ faceSupports S i) :
    ∃ F ∈ visibleSupports S x, A ⊆ insert x F := by
  obtain ⟨⟨has,hsize⟩,u,hu⟩ := mem_faceSupports.mp ha
  have hxA : x ∈ A := by
    by_contra h
    apply hn
    have hs' : A ⊆ S := by
      intro z hz
      rcases mem_insert.mp (has hz) with rfl|hsz
      · exact (h hz).elim
      · exact hsz
    exact mem_faceSupports.mpr ⟨⟨hs',hsize⟩,u,
      fun z hz => hu.1 z (mem_insert_of_mem hz),
      fun z hz => hu.2 z (mem_insert_of_mem hz)⟩
  have hsub : A.erase x ⊆ S := by
    intro z hz
    obtain ⟨hnz,hz⟩ := mem_erase.mp hz
    exact (mem_insert.mp (has hz)).resolve_left hnz
  have hex : ExposesOn S (A.erase x) u := by
    refine ⟨fun z hz => hu.1 z (mem_insert_of_mem hz),?_⟩
    intro z hz
    have hne : z ≠ x := fun he => hx (he ▸ hz)
    rw [hu.2 z (mem_insert_of_mem hz),mem_erase]
    exact iff_and_self.mpr fun _ => hne
  have hux : u x = 0 := (hu.2 x (mem_insert_self _ _)).mpr hxA
  obtain ⟨F,hF,haf⟩ := exists_visible_extension hg hs hx hsub
    (card_erase_le.trans (hsize.le.trans hi)) hex hux.ge
  refine ⟨F,hF,?_⟩
  intro z hz
  by_cases h : z = x
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert_of_mem (haf (mem_erase.mpr ⟨h,hz⟩))

/-- Deterministic face-count change under one insertion. No incidence or
normal-cone hypotheses are supplied. -/
theorem faceSupports_change_le {S : Finset E} {x : E} {i : ℕ}
    (hg : SampleGeneralPosition (insert x S)) (hs : finrank ℝ E ≤ S.card)
    (hi : i < finrank ℝ E) :
    |((faceSupports (insert x S) i).card : ℝ) - (faceSupports S i).card| ≤
      2 ^ (finrank ℝ E + 1) * (visibleSupports S x).card := by
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx, sub_self, abs_zero]
    positivity
  exact face_count_change_le
    (fun _ h => (mem_visibleSupports.mp h).1.2.le)
    (fun _ => lost_face_subset_visible hg hs hx hi)
    (fun _ => gained_face_subset_join hg hs hx hi)

end KiwiLean.R191
