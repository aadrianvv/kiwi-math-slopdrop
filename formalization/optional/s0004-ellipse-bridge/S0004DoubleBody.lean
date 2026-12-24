import S0004BoxPolynomial
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! Doubling the two actual chain spaces. The product body is realized inside the
Euclidean space on `Fin (m+m)` used by polarized volume, rather than a formal
symbol for its product measure. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {m : ℕ}

noncomputable def doubleCoords (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] Space (m+m) where
  toFun p := WithLp.toLp 2 (Fin.addCases p.1 p.2)
  map_add' p q := by
    ext j
    change Fin.addCases (motive:=fun _=>ℝ) (p.1+q.1) (p.2+q.2) j =
      Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 j + Fin.addCases (motive:=fun _=>ℝ) q.1 q.2 j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [Fin.addCases_left,Pi.add_apply]
    · simp only [Fin.addCases_right,Pi.add_apply]
  map_smul' c p := by
    ext j
    change Fin.addCases (motive:=fun _=>ℝ) (c • p.1) (c • p.2) j =
      c * Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [Fin.addCases_left,Pi.smul_apply,smul_eq_mul]
    · simp only [Fin.addCases_right,Pi.smul_apply,smul_eq_mul]

noncomputable def doubleEquiv (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) ≃ᵐ Space (m+m) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Fin m) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv)).trans
      (MeasurableEquiv.toLp 2 (Fin (m+m) → ℝ))

lemma doubleEquiv_apply (p : (Fin m → ℝ) × (Fin m → ℝ)) : doubleEquiv m p = doubleCoords m p := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Equiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv _ (Fin.castAdd m i) = Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 (Fin.castAdd m i)
    rw [Fin.addCases_left]
    exact Equiv.piCongrLeft_sumInl (fun _ : Fin (m+m) => ℝ) finSumFinEquiv p.1 p.2 i
  · change Equiv.piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv _ (Fin.natAdd m i) = Fin.addCases (motive:=fun _=>ℝ) p.1 p.2 (Fin.natAdd m i)
    rw [Fin.addCases_right]
    exact Equiv.piCongrLeft_sumInr (fun _ : Fin (m+m) => ℝ) finSumFinEquiv p.1 p.2 i

lemma doubleEquiv_preserving (m : ℕ) : MeasurePreserving (doubleEquiv m) volume volume :=
  (PiLp.volume_preserving_toLp (Fin (m+m))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m+m) => ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => ℝ)))

noncomputable def doubleBody (K L : ConvexBody (Fin m → ℝ)) : Body (m+m) :=
  ⟨doubleCoords m '' ((K : Set _) ×ˢ (L : Set _)),(K.convex.prod L.convex).linear_image _,
    (K.isCompact.prod L.isCompact).image (doubleCoords m).continuous_of_finiteDimensional,
    (K.nonempty.prod L.nonempty).image _⟩

lemma bodyVolume_doubleBody (K L : ConvexBody (Fin m → ℝ)) :
    bodyVolume (doubleBody K L) = volume.real (K : Set (Fin m → ℝ)) * volume.real (L : Set (Fin m → ℝ)) := by
  have hd : (doubleCoords m : _ → _) = doubleEquiv m := funext fun p => (doubleEquiv_apply p).symm
  change (volume (doubleCoords m '' ((K : Set _) ×ˢ (L : Set _)))).toReal = _
  rw [hd,(doubleEquiv m).image_eq_preimage_symm,(doubleEquiv_preserving m).symm.measure_preimage_equiv]
  change volume.real ((K : Set (Fin m → ℝ)) ×ˢ (L : Set (Fin m → ℝ))) = _
  rw [Measure.volume_eq_prod,measureReal_prod_prod]

lemma doubleBody_add (K L K' L' : ConvexBody (Fin m → ℝ)) :
    doubleBody (K+K') (L+L') = doubleBody K L + doubleBody K' L' := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  change doubleCoords m '' (((↑(K+K') : Set _) ×ˢ (↑(L+L') : Set _))) = _
  rw [ConvexBody.coe_add,ConvexBody.coe_add,← Set.prod_add_prod_comm]
  exact Set.image_add _

@[simp] lemma doubleBody_zero (m : ℕ) : doubleBody (0 : ConvexBody (Fin m → ℝ)) 0 = 0 := by
  apply SetLike.coe_injective
  change doubleCoords m '' (({0} : Set _) ×ˢ ({0} : Set _)) = {0}
  simp
  exact (doubleCoords m).map_zero

lemma doubleBody_nsmul (K L : ConvexBody (Fin m → ℝ)) (q : ℕ) :
    doubleBody (q • K) (q • L) = q • doubleBody K L := by
  induction q with
  | zero => simp
  | succ q ih => rw [succ_nsmul,succ_nsmul,succ_nsmul,doubleBody_add,ih]

noncomputable def coordinateSquare (m : ℕ) (i : Fin m) : Body (m+m) :=
  doubleBody (coordinateSegment i 1) (coordinateSegment i 1)

lemma doubleBody_addBox (K L : ConvexBody (Fin m → ℝ)) (B : Finset (Fin m)) :
    doubleBody (addBox K (fun _ => 1) B) (addBox L (fun _ => 1) B) =
      doubleBody K L + ∑ i ∈ B, coordinateSquare m i := by
  induction B using Finset.induction_on with
  | empty => simp [addBox]
  | @insert i B hi ih =>
    have he (M : ConvexBody (Fin m → ℝ)) : addBox M (fun _ => 1) (insert i B) =
        addBox M (fun _ => 1) B + coordinateSegment i 1 := by
      simp [addBox,Finset.sum_insert hi,add_left_comm,add_comm]
    rw [he,he,doubleBody_add,ih,Finset.sum_insert hi,coordinateSquare]
    abel

#print axioms bodyVolume_doubleBody
#print axioms doubleBody_addBox

end KiwiLean.S0004
