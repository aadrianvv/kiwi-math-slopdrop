import S0004DoubleBody
import S0004SquarePolarization
import KiwiLean.S0004.ConvexChainBody
import KiwiLean.S0004.OrderedSubset

/-! Direct normalized mixed volume of `m` product-body copies and the `m`
coordinate squares, via genuine finite differences of Lebesgue volume. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
lemma coordBody_zero (e : Fin m → ι) : coordBody e (0 : ConvexBody (ι→ℝ)) = 0 := by
  apply SetLike.coe_injective
  change ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp (restrictMap e)) '' {0} = {0}
  simp

omit [DecidableEq ι] in
lemma coordBody_nsmul (e : Fin m → ι) (K : ConvexBody (ι→ℝ)) (q : ℕ) :
    coordBody e (q • K) = q • coordBody e K := by
  induction q with
  | zero => simp [coordBody_zero]
  | succ q ih => rw [succ_nsmul,coordBody_add,ih,succ_nsmul]

omit [DecidableEq ι] in
lemma projectionMass_nsmul (K : ConvexBody (ι→ℝ)) (q : ℕ) (s : Finset ι) :
    projectionMass (↑(q • K)) s = (q:ℝ)^s.card * projectionMass (K:Set _) s := by
  rw [← projectionMass_enum s s.equivFin.symm,← bodyVolume_coordBody,coordBody_nsmul,
    bodyVolume_nsmul,bodyVolume_coordBody,projectionMass_enum]

lemma volume_addUnitBox_stretch (K : ConvexBody (ι→ℝ)) (q : ℕ) (B : Finset ι) :
    volume.real (↑(addBox (q • K) (fun _ => 1) B) : Set (ι → ℝ)) = ∑ S : Finset ι,
      if Sᶜ ⊆ B then (q:ℝ)^S.card * projectionMass (K:Set _) S else 0 := by
  classical
  rw [← projectionMass_univ,projectionMass_addBox (q • K) (fun _ => 1) B Finset.univ (Finset.subset_univ B)]
  simp only [NNReal.coe_one,Finset.prod_const_one,one_mul,projectionMass_nsmul]
  let f (s : Finset ι) : ℝ := if sᶜ ⊆ B then (q:ℝ)^s.card * projectionMass (K:Set _) s else 0
  let e : Equiv.Perm (Finset ι) := compl_involutive.toPerm _
  change _ = ∑ S : Finset ι, f S
  rw [← Equiv.sum_comp e f]
  change _ = ∑ D : Finset ι, if Dᶜᶜ ⊆ B then (q:ℝ)^Dᶜ.card * projectionMass (K:Set _) Dᶜ else 0
  simp only [compl_compl]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun D : Finset ι => D⊆B) = B.powerset := by ext D; simp
  rw [he]
  rfl

lemma doubleBody_active_squares (K L : ConvexBody (Fin m→ℝ)) (q : ℕ) (B : Finset (Fin m)) :
    bodyVolume (q • doubleBody K L + ∑ i ∈ B, coordinateSquare m i) =
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), if Sᶜ ∪ Tᶜ ⊆ B then
        projectionMass (K:Set _) S * projectionMass (L:Set _) T * (q:ℝ)^(S.card+T.card) else 0 := by
  rw [← doubleBody_nsmul,← doubleBody_addBox,bodyVolume_doubleBody,volume_addUnitBox_stretch,volume_addUnitBox_stretch]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : sᶜ ⊆ B <;> by_cases ht : tᶜ ⊆ B <;> simp [Finset.union_subset_iff,hs,ht,pow_add]
  ring

lemma volumeDifferences_square_family (Y : Body (m+m)) (l : List (Fin m)) (hl : l.Nodup)
    (B : Finset (Fin m)) (hB : ∀ i∈l, i∉B) :
    volumeDifferences (l.map (coordinateSquare m)) (Y + ∑ i∈B, coordinateSquare m i) =
      squareDifferences l (fun B => bodyVolume (Y + ∑ i∈B, coordinateSquare m i)) B := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hl1,hl2⟩ := List.nodup_cons.mp hl
    have H := hB i (List.mem_cons_self ..)
    have hb (j) (hj : j∈l) := hB j (List.mem_cons_of_mem _ hj)
    have hbi (j) (hj : j∈l) : j∉insert i B := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h
      · exact hl1 hj
      · exact hb _ hj h
    let Q := coordinateSquare m
    have he : (Y + ∑ j∈B, Q j) + Q i = Y + ∑ j∈insert i B, Q j := by rw [Finset.sum_insert H]; abel
    change volumeDifferences (l.map Q) ((Y + ∑ j∈B, Q j) + Q i) - volumeDifferences (l.map Q) (Y + ∑ j∈B, Q j) = _
    rw [he,ih hl2 _ hbi,ih hl2 _ hb]
    rfl

lemma volumeDifferences_diagonal_and_tail {n : ℕ} (Y : Body n) (L : List (Body n))
    (f : ℝ → ℝ) (hf : ∀ j : ℕ, volumeDifferences L (j • Y) = f j) (k q : ℕ) :
    volumeDifferences (List.replicate k Y ++ L) (q • Y) = ((fwdDiff (1 : ℝ))^[k] f) q := by
  induction k generalizing q with
  | zero => exact hf q
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,Function.iterate_succ_apply',fwdDiff]
    change volumeDifferences (List.replicate k Y ++ L) (q • Y + Y) -
      volumeDifferences (List.replicate k Y ++ L) (q • Y) = _
    rw [← succ_nsmul,ih,ih,Nat.cast_succ]

/-- The actual finite-difference polarization, without a mixed-volume
multilinearity or AF hypothesis. Scaled form avoids division at the statement. -/
theorem mixedVolume_product_squares (K L : ConvexBody (Fin m→ℝ)) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m => doubleBody K L) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m), projectionMass (K:Set _) S * projectionMass (L:Set _) Sᶜ := by
  let a (S T : Finset (Fin m)) := projectionMass (K:Set _) S * projectionMass (L:Set _) T
  let f (q : ℝ) := ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), if Disjoint S T then a S T*q^(S.card+T.card) else 0
  let Q := coordinateSquare m
  let Y := doubleBody K L
  let l := List.finRange m
  have hl : l.Nodup := List.nodup_finRange m
  have hu : l.toFinset = Finset.univ := by ext i; simp [l]
  have hf (q : ℕ) : volumeDifferences (l.map Q) (q • Y) = f q := by
    have H := volumeDifferences_square_family (q • Y) l hl ∅ (by simp)
    simp only [Finset.sum_empty,add_zero] at H
    rw [H]
    change squareDifferences l (fun B => bodyVolume (q • doubleBody K L + ∑ i∈B, coordinateSquare m i)) ∅ = _
    simp only [doubleBody_active_squares]
    exact squareDifferences_assignments l hl hu _
  have endeq := volumeDifferences_diagonal_and_tail Y (l.map Q) f hf m 0
  simp only [zero_nsmul,Nat.cast_zero] at endeq
  have hd := diagonalDifferences_assignments a
  simp only [Fintype.card_fin] at hd
  have hp : (List.ofFn Q) = l.map Q := List.ofFn_eq_map
  unfold mixedVolume
  rw [List.ofFn_fin_append,List.ofFn_const,hp]
  change (↑(m+m).factorial :ℝ) * (volumeDifferences (List.replicate m Y ++ l.map Q) 0 / ↑(m+m).factorial) = _
  rw [mul_div_cancel₀ _ (by positivity),endeq]
  exact hd

/-- The same concave chain polytope, before the doubling map into Euclidean space. -/
noncomputable def piPolygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : ConvexBody (Fin m → ℝ) := by
  refine ⟨PolygonalPoly x U,?_,?_,?_⟩
  · rw [polygonalPoly_eq hx]; exact chainPoly_convex ..
  · rw [polygonalPoly_eq hx]; exact chainPoly_isCompact ..
  · rw [polygonalPoly_eq hx]; exact ⟨0,zero_mem_chainPoly _ hU⟩

/-- Equation (3) for the actual chain polytopes. Each mass on the right is the
Lebesgue measure of the restricted polygonal chain by `projectionMass_polygonal`. -/
theorem mixedVolume_polygonal_product (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m =>
      doubleBody (piPolygonalBody x hx U hU) (piPolygonalBody x hx V hV)) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m),
        projectionMass (PolygonalPoly x U) S * projectionMass (PolygonalPoly x V) Sᶜ :=
  mixedVolume_product_squares (piPolygonalBody x hx U hU) (piPolygonalBody x hx V hV)

lemma projectionMass_eq_volume_selectedChain (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hU : ConcaveChain x U) (s : Finset (Fin m)) :
    projectionMass (PolygonalPoly x U) s = volume.real (selectedChain x U s) := by
  rw [← projectionMass_enum s (s.orderIsoOfFin rfl).toEquiv]
  exact congrArg volume.real (selectedChain_eq_image x hx U hU₀ hU s)

/-- Manuscript equation (3), with the coefficient expressed in the *intrinsic*
original sorted knot sequences for `S` and its complement. No reparametrization,
volume identity, or separate positivity hypothesis is left to the caller. -/
theorem chain_assignments_as_actual_mixedVolume (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hV₀ : ∀ i, 0≤V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    ((m+m).factorial : ℝ) * mixedVolume (Fin.append (fun _ : Fin m =>
      doubleBody (piPolygonalBody x hx U hU₀) (piPolygonalBody x hx V hV₀)) (coordinateSquare m)) =
      (m.factorial : ℝ) * ∑ S : Finset (Fin m),
        volume.real (selectedChain x U S) * volume.real (selectedChain x V Sᶜ) := by
  rw [mixedVolume_polygonal_product]
  simp only [projectionMass_eq_volume_selectedChain x hx U hU₀ hU,projectionMass_eq_volume_selectedChain x hx V hV₀ hV]

#print axioms chain_assignments_as_actual_mixedVolume
#print axioms mixedVolume_polygonal_product
#print axioms mixedVolume_product_squares
end KiwiLean.S0004
