import KiwiLean.S0047.BandSignProjection
/-! Detect a vector-valued strip orbit *before* selecting its high-factor sign.
The detecting band sign can depend on the target, but does not depend on which
of two embeddings of that same smaller Specht is used afterwards. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

lemma scalar_expansion {b k d : ℕ} (L : WordSpace b k →ₗ[ℂ] WordSpace b d) (y : WordSpace b k) (z : Fin b→Fin d) :
    L y z = ∑ c : Fin b→Fin k, y c * L (Pi.single c 1) z := by
  classical
  have he : y = ∑ c : Fin b→Fin k, y c • (Pi.single c 1 : WordSpace b k) := by
    ext c; simp [Pi.single_apply]
  conv_lhs => rw [he,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

theorem band_vector_detection {a b k d : ℕ} {ν : YoungDiagram} {X : Type*} [AddCommGroup X] [Module ℂ X]
    (r : Tableau a ν) (Q : X →ₗ[ℂ] ((Fin b→Fin k)→Specht r)) (hQ : Q≠0) (u : WordSpace b (d*d))
    (hband : ∀ (η : YoungDiagram) (t : Tableau b η), η.colLen 0 ≤ k →
      ∃ L : Representation.IntertwiningMap (spechtRep t) (cyclic (wordRep _ _) u).toRepresentation, L≠0) :
    ∃ (q : Bool) (L : Representation.IntertwiningMap (wordRep b k) (wordRep b (d*d))) (x : X) (z : Fin b→Fin (d*d)),
      (∀ y, L y∈cyclic (wordRep _ _) (sectorProj _ _ q u)) ∧
        ∑ c : Fin b→Fin k, L (Pi.single c 1) z • Q x c ≠ 0 := by
  classical
  obtain ⟨x,c,w,hw⟩ : ∃ x c w, (Q x c).val w≠0 := by
    by_contra he; push Not at he; apply hQ
    apply LinearMap.ext; intro x; funext c; apply Subtype.ext; funext w; exact he x c w
  let ℓ : Specht r →ₗ[ℂ] ℂ := (LinearMap.proj w).comp (spechtSub r).toSubmodule.subtype
  let y : WordSpace b k := fun c => ℓ (Q x c)
  have hy : y≠0 := fun he => hw (congrFun he c)
  obtain ⟨L,hL⟩ := word_support_separates (cyclic (wordRep _ _) u).toRepresentation hband y hy
  let L' := (subrepInclusion (cyclic (wordRep _ _) u)).comp L
  have hL' : L' y ≠ 0 := fun he => hL (Subtype.ext he)
  obtain ⟨q,hq⟩ := some_sector (L' y) hL'
  let K := (sectorProj _ _ q).comp L'
  obtain ⟨z,hz⟩ : ∃ z, K y z≠0 := by
    by_contra he; push Not at he; exact hq (funext he)
  refine ⟨q,K,x,z,fun t => intertwiner_cyclic_mem (sectorProj _ _ q) u _ (L t).property,?_⟩
  intro he; have E := congrArg ℓ he
  rw [map_sum,map_zero] at E
  apply hz
  rw [show K y z= _ from scalar_expansion K.toLinearMap y z]
  simp only [map_smul,smul_eq_mul] at E
  exact (Finset.sum_congr rfl (fun c _ => mul_comm _ _)).trans E

#print axioms band_vector_detection
end
end KiwiLean.S0047.Cut
