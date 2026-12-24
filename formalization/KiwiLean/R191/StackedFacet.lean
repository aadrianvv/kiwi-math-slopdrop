import KiwiLean.R191.FaceShellChange

/-!
# R191: a local face-count witness for the lower bound

A simplex has one distinguished tip and d base points. Every remaining
point of the original sample is strictly beyond the base as seen from
the tip, but inside all the side halfspaces. Adding the tip then stacks
a single facet. This increases the number of faces of *each* dimension
below d, in general position and d ≥ 2. A second possible location
inside the old convex hull leaves the counts unchanged.
-/

set_option autoImplicit false

open Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {b : AffineBasis (Option (Fin d)) ℝ E} {S : Finset E}

noncomputable def stackBase (b : AffineBasis (Option (Fin d)) ℝ E) : Finset E :=
  univ.image (fun i : Fin d => b (some i))

theorem mem_stackBase {z : E} : z ∈ stackBase b ↔ ∃ i, b (some i) = z := by
  simp [stackBase]

theorem card_stackBase (b : AffineBasis (Option (Fin d)) ℝ E) : (stackBase b).card = d := by
  have hi : Function.Injective (fun i : Fin d => b (some i)) :=
    fun _ _ he => Option.some.inj (b.ind.injective he)
  rw [stackBase,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem tip_notMem_stackBase (b : AffineBasis (Option (Fin d)) ℝ E) :
    b none ∉ stackBase b := by
  rintro h
  obtain ⟨i,hi⟩ := mem_stackBase.mp h
  exact Option.some_ne_none i (b.ind.injective hi)

/-- Strict cone inequalities, stated on the old sample only. -/
def Stacks (b : AffineBasis (Option (Fin d)) ℝ E) (S : Finset E) : Prop :=
  stackBase b ⊆ S ∧ ∀ z ∈ S, z ∉ stackBase b →
    b.coord none z < 0 ∧ ∀ i, 0 < b.coord (some i) z

theorem Stacks.tip_notMem (hb : Stacks b S) : b none ∉ S := by
  intro h
  have hn := (hb.2 _ h (tip_notMem_stackBase b)).1
  rw [b.coord_apply_eq] at hn
  exact zero_lt_one.not_gt hn

private theorem affine_sum_eval {ι : Type*} (T : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ) (z : E) :
    (∑ i ∈ T, f i) z = ∑ i ∈ T, f i z := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; rfl
  | @insert a T ha ih =>
    rw [sum_insert ha,sum_insert ha]
    change f a z + (∑ i ∈ T, f i) z = _
    rw [ih]

/-- Affine interpolation in the tip and base coordinates. -/
private theorem stack_eval (b : AffineBasis (Option (Fin d)) ℝ E)
    (u : E →ᵃ[ℝ] ℝ) (z : E) :
    u z = u (b none) * b.coord none z + ∑ i : Fin d, u (b (some i)) * b.coord (some i) z := by
  let v : E →ᵃ[ℝ] ℝ := ∑ i, u (b i) • b.coord i
  have he (y : E) : v y = ∑ i, u (b i) * b.coord i y := affine_sum_eval _ _ _
  have huv : u = v := by
    refine AffineMap.ext_on b.tot ?_
    rintro _ ⟨i,rfl⟩
    rw [he,sum_eq_single_of_mem i (mem_univ _) ?_,b.coord_apply_eq,mul_one]
    intro j _ hj
    rw [b.coord_apply_ne hj,mul_zero]
  calc
    u z = v z := congrArg (fun w : E →ᵃ[ℝ] ℝ => w z) huv
    _ = _ := by rw [he,Fintype.sum_option]

/-- A support that is positive at the tip cannot be tight at any old
point other than a base point. -/
theorem Stacks.visible_subset (hb : Stacks b S) {A : Finset E} {u : E →ᵃ[ℝ] ℝ}
    (ha : A ⊆ S) (hu : ExposesOn S A u) (hp : 0 < u (b none)) : A ⊆ stackBase b := by
  intro z hz
  by_contra hn
  obtain ⟨ht,hc⟩ := hb.2 z (ha hz) hn
  have hneg : u z < 0 := by
    rw [stack_eval b u]
    refine add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp ht) (sum_nonpos ?_)
    exact fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (hu.1 _ (hb.1 (mem_stackBase.mpr ⟨i,rfl⟩))) (hc i).le
  exact hneg.ne ((hu.2 _ (ha hz)).mpr hz)

/-- For every proper subset A of the base, the join of A with the tip
is exposed. Sum the side coordinates that vanish on A. -/
theorem Stacks.join_exposed (hb : Stacks b S) {A : Finset E}
    (ha : A ⊆ stackBase b) (hsize : A.card < d) :
    ∃ u, ExposesOn (insert (b none) S) (insert (b none) A) u := by
  let T := univ.filter (fun i : Fin d => b (some i) ∉ A)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (hsize.trans_eq (card_stackBase b).symm)
  obtain ⟨i,rfl⟩ := mem_stackBase.mp hz
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hz'⟩⟩
  let v := ∑ j ∈ T, b.coord (some j)
  have he (y : E) : v y = ∑ j ∈ T, b.coord (some j) y := affine_sum_eval _ _ _
  have hv (y : E) (hy : y ∈ insert (b none) S) :
      0 ≤ v y ∧ (v y = 0 ↔ y ∈ insert (b none) A) := by
    rw [he]
    rcases mem_insert.mp hy with rfl | hy
    · simp [b.coord_apply]
    by_cases h : y ∈ stackBase b
    · obtain ⟨j,rfl⟩ := mem_stackBase.mp h
      have hn : b (some j) ≠ b none := fun h => Option.some_ne_none _ (b.ind.injective h)
      by_cases hj : b (some j) ∈ A
      · have hz : ∑ k ∈ T, b.coord (some k) (b (some j)) = 0 := by
          refine sum_eq_zero fun k hk => b.coord_apply_ne ?_
          rintro heq
          cases heq
          exact (mem_filter.mp hk).2 hj
        simp [hz,hj]
      · have hjt : j ∈ T := mem_filter.mpr ⟨mem_univ _,hj⟩
        rw [sum_eq_single_of_mem j hjt ?_,b.coord_apply_eq]
        · simp [hn,hj]
        · exact fun k _ hne => b.coord_apply_ne (fun h => hne (Option.some.inj h))
    · have hp := sum_pos (fun j (_ : j ∈ T) => (hb.2 y hy h).2 j) ht
      exact ⟨hp.le,iff_of_false hp.ne' (fun h' =>
        h (ha ((mem_insert.mp h').resolve_left (fun he' => hb.tip_notMem (he' ▸ hy)))))⟩
  refine ⟨-v,fun y hy => neg_nonpos.mpr (hv y hy).1,fun y hy => ?_⟩
  exact neg_eq_zero.trans (hv y hy).2

/-- Removing the tip from a proper join still leaves an exposed face.
Tilt the join slack slightly towards the base. -/
theorem Stacks.base_exposed (hb : Stacks b S) {A : Finset E}
    (ha : A ⊆ stackBase b) (hsize : A.card < d) :
    ∃ u, ExposesOn (insert (b none) S) A u := by
  obtain ⟨v,hv⟩ := hb.join_exposed ha hsize
  have he (y : E) (hy : y ∈ S) : v y = 0 ↔ y ∈ A := by
    have hh : y ≠ b none := fun h => hb.tip_notMem (h ▸ hy)
    rw [hv.2 y (mem_insert_of_mem hy),mem_insert,or_iff_right hh]
  have hev : ExposesOn S A v := ⟨fun y hy => hv.1 _ (mem_insert_of_mem hy),he⟩
  have hzero (y : E) (hy : y ∈ A) : (-b.coord none) y = 0 := by
    obtain ⟨i,rfl⟩ := mem_stackBase.mp (ha hy)
    change -b.coord none (b (some i)) = 0
    simp [b.coord_apply]
  obtain ⟨B,r,hab,_,hr,hB,_⟩ := tilt_support (ha.trans hb.1) hev hzero
  let w := v + r • (-b.coord none)
  have hw (y : E) (hy : y ∈ insert (b none) S) :
      w y ≤ 0 ∧ (w y = 0 → y ≠ b none) := by
    rcases mem_insert.mp hy with rfl | hy
    · have hvt : v (b none) = 0 := (hv.2 _ (mem_insert_self _ _)).mpr (mem_insert_self _ _)
      have hwt : w (b none) < 0 := by
        change v (b none) + r * -b.coord none (b none) < 0
        rw [hvt,b.coord_apply_eq]
        linarith
      exact ⟨hwt.le,fun h => (hwt.ne h).elim⟩
    exact ⟨hB.1 y hy,fun _ h => hb.tip_notMem (h ▸ hy)⟩
  refine ⟨v+w,fun y hy => add_nonpos (hv.1 y hy) (hw y hy).1,fun y hy => ?_⟩
  change v y + w y = 0 ↔ _
  constructor
  · intro h
    have h' : v y = 0 := by linarith [(hv.1 y hy),(hw y hy).1]
    exact (mem_insert.mp ((hv.2 y hy).mp h')).resolve_left ((hw y hy).2 (by linarith))
  · intro h
    rw [(he y (hb.1 (ha h))).mpr h,zero_add]
    exact (hB.2 _ (hb.1 (ha h))).mpr (hab h)

variable [FiniteDimensional ℝ E]

/-- Every lost support was the entire base facet. -/
theorem Stacks.lost_eq_base (hb : Stacks b S) {A : Finset E} {i : ℕ}
    (hg : SampleGeneralPosition (insert (b none) S)) (hi : i < finrank ℝ E)
    (ha : A ∈ faceSupports S i) (hl : A ∉ faceSupports (insert (b none) S) i) :
    A = stackBase b := by
  have hd : d = finrank ℝ E := by simpa using b.card_eq_finrank_add_one
  have hs : finrank ℝ E ≤ S.card := by
    rw [← hd,← card_stackBase b]
    exact card_le_card hb.1
  obtain ⟨F,hF,hAF⟩ := lost_face_subset_visible hg hs hb.tip_notMem hi ha hl
  obtain ⟨⟨hf,_⟩,u,hu,hp⟩ := mem_visibleSupports.mp hF
  have has := hAF.trans (hb.visible_subset hf hu hp)
  by_contra hn
  have hc : A.card < d := by
    rw [← card_stackBase b]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨has,hn⟩)
  obtain ⟨⟨ha',hcard⟩,_⟩ := mem_faceSupports.mp ha
  exact hl (mem_faceSupports.mpr ⟨⟨ha'.trans (subset_insert _ _),hcard⟩,hb.base_exposed has hc⟩)

omit [FiniteDimensional ℝ E] in
/-- Each i-element subset of the base gives a distinct new i-face. -/
theorem Stacks.gain_ge_choose (hb : Stacks b S) {i : ℕ} (hi : i < d) :
    d.choose i ≤ (faceSupports (insert (b none) S) i \ faceSupports S i).card := by
  have hcard : ((stackBase b).powersetCard i).card = d.choose i := by
    rw [card_powersetCard,card_stackBase]
  rw [← hcard]
  apply card_le_card_of_injOn (fun A => insert (b none) A)
  · intro A hA
    obtain ⟨ha,hac⟩ := mem_powersetCard.mp hA
    have hn : b none ∉ A := fun h => tip_notMem_stackBase b (ha h)
    refine mem_sdiff.mpr ⟨mem_faceSupports.mpr ⟨⟨?_,?_⟩,hb.join_exposed ha (hac.trans_lt hi)⟩,?_⟩
    · exact insert_subset_iff.mpr ⟨mem_insert_self _ _, (ha.trans hb.1).trans (subset_insert _ _)⟩
    · rw [card_insert_of_notMem hn,hac]
    · intro h
      exact hb.tip_notMem ((mem_faceSupports.mp h).1.1 (mem_insert_self _ _))
  · intro A hA B hB he
    have hn (G : Finset E) (hG : G ∈ (stackBase b).powersetCard i) : b none ∉ G :=
      fun h => tip_notMem_stackBase b ((mem_powersetCard.mp hG).1 h)
    exact (erase_insert (hn A hA)).symm.trans <| (congrArg (fun T : Finset E => T.erase (b none))
      he).trans (erase_insert (hn B hB))

/-- The gain strictly exceeds the loss, simultaneously for every face index. -/
theorem Stacks.faceSupports_lt (hb : Stacks b S) {i : ℕ}
    (hg : SampleGeneralPosition (insert (b none) S)) (hd : 2 ≤ d) (hi : i < d) :
    (faceSupports S i).card < (faceSupports (insert (b none) S) i).card := by
  have hdim : d = finrank ℝ E := by simpa using b.card_eq_finrank_add_one
  have hlo (A : Finset E) (h : A ∈ faceSupports S i \ faceSupports (insert (b none) S) i) :
      A = stackBase b := hb.lost_eq_base hg (hi.trans_eq hdim) (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have hgains := hb.gain_ge_choose hi
  have h₁ := card_sdiff_add_card_inter (faceSupports S i) (faceSupports (insert (b none) S) i)
  have h₂ := card_sdiff_add_card_inter (faceSupports (insert (b none) S) i) (faceSupports S i)
  rw [inter_comm] at h₂
  by_cases he : i+1 = d
  · have hsmall : (faceSupports S i \ faceSupports (insert (b none) S) i).card ≤ 1 :=
      card_le_one.mpr fun A hA B hB => (hlo A hA).trans (hlo B hB).symm
    have hchoose : d.choose i = d := by
      rw [show i = d - 1 by omega,Nat.choose_symm (show 1 ≤ d by omega),Nat.choose_one_right]
    rw [hchoose] at hgains
    omega
  · have hzero : (faceSupports S i \ faceSupports (insert (b none) S) i).card = 0 := by
      by_contra! h
      obtain ⟨A,hA⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have hc := (mem_faceSupports.mp (mem_sdiff.mp hA).1).1.2
      rw [hlo A hA,card_stackBase] at hc
      exact he hc.symm
    have hpos := Nat.choose_pos hi.le
    omega

/-- Two possible locations for the last sample point. A location in the
old hull does not change it, whereas the stacking location raises each
face count by at least one. -/
theorem Stacks.hullFaceCount_gap (hb : Stacks b S) {i : ℕ} {y : E}
    (hg : SampleGeneralPosition (insert (b none) S)) (hs : d + 1 ≤ S.card)
    (hd : 2 ≤ d) (hi : i < d) (hy : y ∈ convexHull ℝ (↑S : Set E)) :
    hullFaceCount i (insert y (↑S : Set E)) + 1 ≤
      hullFaceCount i (insert (b none) (↑S : Set E)) := by
  have hdim : d = finrank ℝ E := by simpa using b.card_eq_finrank_add_one
  have hc : convexHull ℝ (insert y (↑S : Set E)) = convexHull ℝ (↑S : Set E) := by
    apply Set.Subset.antisymm
    · exact convexHull_min (Set.insert_subset hy (subset_convexHull ℝ _)) (convex_convexHull ℝ _)
    · exact convexHull_mono (Set.subset_insert _ _)
  have hg' : SampleGeneralPosition S :=
    fun A hA hsize => hg A (hA.trans (subset_insert _ _)) hsize
  have hs' : finrank ℝ E + 1 ≤ S.card := by rwa [← hdim]
  have hi' := hi.trans_eq hdim
  rw [hullFaceCount,hullFaceCount,hc,← coe_insert,exposedFaces_ncard hg' hs' hi',
    exposedFaces_ncard hg (hs'.trans (card_le_card (subset_insert _ _))) hi']
  exact_mod_cast hb.faceSupports_lt hg hd hi

end KiwiLean.R191
