import KiwiLean.R400.BEWallReflection

/-!
# A lambda sheet meets at most one wall of the BE tile

Work over a convex open patch missing the punctures, invariant under
complex conjugation if it meets the real axis. On touching any wall, a
lift must agree everywhere with its reflection (by covering uniqueness).
In particular its entire real trace belongs to that wall. Disjointness
of the three walls now shows that the sheet either stays in the tile
or folds into it using just one reflection.
-/

namespace KiwiLean.R400.BESheetFolding

open Set Metric Function Complex UpperHalfPlane
open BEWallReflection ReflectedSlit ThetaSlitBridge ThetaLambdaCovering LambdaCompactReduction
open scoped ComplexConjugate

noncomputable section

structure Patch (U : Set ℂ) : Prop where
  opened : IsOpen U
  convex : Convex ℝ U
  avoids : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1
  symmetric : ∀ z ∈ U, conj z = z → MapsTo conj U U

structure Sheet (U : Set ℂ) (S : ℂ → ℂ) : Prop where
  cont : ContinuousOn S U
  upper : MapsTo S U upperHalf
  value : ∀ z ∈ U, thetaUpperModularData.value (S z) = z

variable {U : Set ℂ} {S : ℂ → ℂ}

/-- The size of the patch is independent of the prescribed preimage. -/
theorem Patch.lift (u : Patch U) {w : ℂ} (hw : w ∈ upperHalf)
    (base : thetaUpperModularData.value w ∈ U) :
    ∃ S : ℂ → ℂ, Sheet U S ∧ S (thetaUpperModularData.value w) = w := by
  classical
  let z : U := ⟨_, base⟩
  let t : ℍ := ⟨w, hw⟩
  let _ : ContractibleSpace U := u.convex.contractibleSpace ⟨_, base⟩
  let _ : LocallyPathConnectedSpace U := u.opened.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let j : C(U, PuncturedPlane) := ⟨fun x => ⟨x, u.avoids _ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨L, ⟨start, projects⟩, _⟩ := existsUnique_lambda_lift j z t rfl
  let S : ℂ → ℂ := fun y => if hy : y ∈ U then (L ⟨y,hy⟩:ℂ) else 0
  have eq (y : ℂ) (hy : y ∈ U) : S y = (L ⟨y,hy⟩:ℂ) := by simp [S, hy]
  refine ⟨S, ⟨?_, ?_, ?_⟩, (eq _ base).trans (congrArg UpperHalfPlane.coe start)⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (UpperHalfPlane.continuous_coe.comp L.continuous).congr fun y => (eq _ y.2).symm
  · intro y hy
    rw [eq y hy]
    exact (L ⟨y,hy⟩).im_pos
  · intro y hy
    rw [eq y hy]
    exact congrArg Subtype.val (congrFun projects ⟨y,hy⟩)

private theorem Sheet.unique {T : ℂ → ℂ} (p : Sheet U S) (q : Sheet U T)
    (u : Patch U) {x : ℂ} (hx : x ∈ U) (same : S x = T x) : EqOn S T U := by
  let a : U → ℍ := fun z => ⟨S z, p.upper z.2⟩
  let b : U → ℍ := fun z => ⟨T z, q.upper z.2⟩
  have ca : Continuous a :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp p.cont)
  have cb : Continuous b :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp q.cont)
  have proj : lambdaMap ∘ a = lambdaMap ∘ b :=
    funext fun z => Subtype.ext ((p.value _ z.2).trans (q.value _ z.2).symm)
  let _ : ContractibleSpace U := u.convex.contractibleSpace ⟨x, hx⟩
  have eq := lambdaMap_isCoveringMap.eq_of_comp_eq ca cb proj ⟨x,hx⟩ (UpperHalfPlane.ext same)
  exact fun z hz => congrArg UpperHalfPlane.coe (congrFun eq ⟨z,hz⟩)

private theorem Sheet.real (p : Sheet U S) {i : Wall} {z : ℂ}
    (hz : z ∈ U) (contact : side i (S z) = 0) : conj z = z := by
  have eq := modular_real_on_slitSide thetaUpperModularData (wall_is_side (p.upper hz) contact)
  rw [p.value z hz] at eq
  exact conj_eq_iff_im.mpr eq

theorem Sheet.reflection (p : Sheet U S) (u : Patch U)
    {i : Wall} {x : ℂ} (hx : x ∈ U) (contact : side i (S x) = 0) :
    MapsTo conj U U ∧ ∀ z ∈ U, reflect i (S z) = S (conj z) := by
  have real := p.real hx contact
  have sym := u.symmetric _ hx real
  let T (z : ℂ) := reflect i (S (conj z))
  have t : Sheet U T := by
    refine ⟨(reflect_cont i).comp (p.cont.comp continuous_star.continuousOn sym)
      (p.upper.comp sym), fun _ hz => reflect_upper i (p.upper (sym hz)), ?_⟩
    intro z hz
    unfold T
    rw [reflect_value _ _ (p.upper (sym hz)), p.value _ (sym hz), conj_conj]
  have eq : EqOn T S U := t.unique p u hx (by unfold T; rw [real, wall_fixed i (p.upper hx) contact])
  refine ⟨sym, ?_⟩
  intro z hz
  have h := eq (sym hz)
  unfold T at h
  rwa [conj_conj] at h

/-- All walls except the touched one keep the original sign throughout
the sheet, even at points lying outside the original tile. -/
theorem Sheet.fold (p : Sheet U S) (u : Patch U) {x : ℂ} (hx : x ∈ U)
    (start : S x ∈ tile) :
    MapsTo S U tile ∨ ∃ i : Wall, MapsTo conj U U ∧
      (∀ z ∈ U, 0 ≤ side i (S z) → S z ∈ tile) ∧
      (∀ z ∈ U, side i (S z) ≤ 0 → S (conj z) ∈ tile) ∧
      (∀ z ∈ U, side i (S z) = 0 → conj z = z ∧ S z ∈ slitSide) := by
  have touch (j : Wall) {z : ℂ} (hz : z ∈ U) (neg : side j (S z) < 0) :
      ∃ y ∈ U, side j (S y) = 0 :=
    u.convex.isPreconnected.intermediate_value hz hx ((side_cont j).comp p.cont p.upper)
      ⟨neg.le, start.2 j⟩
  by_cases some : ∃ i : Wall, ∃ y ∈ U, side i (S y) = 0
  · obtain ⟨i, y, hy, hit⟩ := some
    obtain ⟨sym, reflection⟩ := p.reflection u hy hit
    have positive {z : ℂ} (hz : z ∈ U) (s : 0 ≤ side i (S z)) : S z ∈ tile := by
      refine ⟨p.upper hz, ?_⟩
      intro j
      by_contra! neg
      obtain ⟨w, hw, contact⟩ := touch j hz neg
      have fix := reflection w hw
      rw [p.real hw contact] at fix
      have reverse := side_reflect i (S w)
      rw [fix] at reverse
      have same := walls_disjoint (p.upper hw) (i := i) (j := j) (by linarith) contact
      subst j
      exact neg.not_ge s
    refine Or.inr ⟨i, sym, fun _ => positive, ?_, ?_⟩
    · intro z hz neg
      apply positive (sym hz)
      rw [← reflection z hz, side_reflect]
      exact neg_nonneg.mpr neg
    · exact fun _ hz h => ⟨p.real hz h, wall_is_side (p.upper hz) h⟩
  · left
    intro z hz
    refine ⟨p.upper hz, ?_⟩
    intro j
    exact le_of_not_gt (fun neg => some ⟨j, touch j hz neg⟩)

end
end KiwiLean.R400.BESheetFolding
