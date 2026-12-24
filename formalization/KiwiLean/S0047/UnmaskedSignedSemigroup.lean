import KiwiLean.S0047.ProjectedAmbient
import KiwiLean.S0047.SignedSourceTranspose

/-! Literal signed semigroup for ordinary (uncompressed) Specht squares. The size of
the common word alphabet is chosen internally, so no ambient rank bound is assumed.
Transposing both input sources produces the vertical-source variant as well. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open scoped TensorProduct

lemma unmasked_injective {n d D : ℕ} (h : d≤D) :
    Function.Injective (maskAlphabet (n:=n) h (fun _ => True)) := by
  intro x y he
  apply letterLift_injective (pairLetterMap (Fin.castLE h) (Fin.castLE h))
    (pairLetterMap_injective _ _ (Fin.castLE_injective _) (Fin.castLE_injective _))
  funext w
  have E := congrFun he w
  let φ := pairLetterMap (Fin.castLE h) (Fin.castLE h)
  change coordinateProjection (fun _ : Fin n → Fin (D*D) => ∀ _i : Fin n, True) (letterLift φ x) w = coordinateProjection (fun _ : Fin n → Fin (D*D) => ∀ _i : Fin n, True) (letterLift φ y) w at E
  simpa only [coordinateProjection_apply,implies_true,ite_true] using E

lemma compressed_of_injective {n e : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (p : Bool) (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e))
    (ha : Function.Injective A) (H : 0 < signedMultiplicity a t p) : CompressedOccurrence a t p A := by
  obtain ⟨f,hf⟩ := (signedMultiplicity_pos_iff a t p).mp H
  let M := compressedMap a p A
  let R : Representation.IntertwiningMap (signedSquare (spechtRep a) p).toRepresentation M.range.toRepresentation := {
    toLinearMap := M.toLinearMap.rangeRestrict
    isIntertwining' := fun g => by apply LinearMap.ext; intro z; apply Subtype.ext; exact LinearMap.congr_fun (M.isIntertwining' g) z }
  refine ⟨R.comp f,?_⟩
  intro he; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x; apply Subtype.ext
  apply spechtTensorMap_injective a a
  apply ha
  have H := congrArg (fun L : Representation.IntertwiningMap (spechtRep t) M.range.toRepresentation => (L x).val) he
  change A (spechtTensorMap a a (f x).val) = 0 at H
  exact H.trans ((congrArg A (map_zero (spechtTensorMap a a))).trans (map_zero A)).symm

theorem signed_semigroup {k l : ℕ} (p q : Bool) (rs ss us vs : List ℕ)
    (a : Tableau k (columnShape rs)) (b : Tableau l (columnShape ss))
    (t : Tableau k (columnShape us)) (s : Tableau l (columnShape vs))
    (ab : Tableau (k+l) (columnShape (rs++ss))) (ts : Tableau (k+l) (columnShape (us++vs)))
    (h₁ : 0 < signedMultiplicity a t p) (h₂ : 0 < signedMultiplicity b s q) :
    0 < signedMultiplicity ab ts (p==q) := by
  let D := max ((columnShape rs).colLen 0) (max ((columnShape ss).colLen 0) ((columnShape (rs++ss)).colLen 0))
  have ha : (columnShape rs).colLen 0 ≤ D := by dsimp [D]; omega
  have hb : (columnShape ss).colLen 0 ≤ D := by dsimp [D]; omega
  have hab : (columnShape (rs++ss)).colLen 0 ≤ D := by dsimp [D]; omega
  exact (compressed_signed_semigroup (fun _ => True) p q rs ss us vs a b t s ab ts ha hb hab
    (compressed_of_injective a t p _ (unmasked_injective ha) h₁)
    (compressed_of_injective b s q _ (unmasked_injective hb) h₂)).ambient

theorem signed_vertical_semigroup {k l : ℕ} (p q : Bool) (rs ss us vs : List ℕ)
    (a : Tableau k (columnShape rs)) (b : Tableau l (columnShape ss))
    (t : Tableau k (columnShape us)) (s : Tableau l (columnShape vs))
    (ab : Tableau (k+l) (columnShape (rs++ss))) (ts : Tableau (k+l) (columnShape (us++vs)))
    (h₁ : 0 < signedMultiplicity (transposeTableau a) t p)
    (h₂ : 0 < signedMultiplicity (transposeTableau b) s q) :
    0 < signedMultiplicity (transposeTableau ab) ts (p==q) := by
  rw [←signedMultiplicity_source_transpose] at h₁ h₂ ⊢
  exact signed_semigroup p q _ _ _ _ a b t s ab ts h₁ h₂

#print axioms signed_semigroup
#print axioms signed_vertical_semigroup
end
end KiwiLean.S0047.Contraction
