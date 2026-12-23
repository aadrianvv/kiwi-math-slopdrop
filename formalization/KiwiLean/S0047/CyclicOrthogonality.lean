import KiwiLean.S0047.SignedCyclic

/-! Hermitian orthogonality to the exchanged coefficient word is a checkable criterion for
double signed cyclic support. One vector from the image of the target Specht suffices. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private def wordProject (n d : ℕ) (p : Bool) :
    Representation.IntertwiningMap (wordRep n (d*d)) (wordRep n (d*d)) :=
  Representation.IntertwiningMap.id _ + flipSign ℂ p • pairFlip n d

private lemma wordProject_apply {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) :
    wordProject n d p x = x + flipSign ℂ p • pairFlip n d x := rfl

private lemma wordProject_eigen {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) :
    pairFlip n d (wordProject n d p x) = flipSign ℂ p • wordProject n d p x := by
  cases p <;> simp [wordProject_apply, flipSign, pairFlip_involutive n d x, add_comm]

private lemma wordProject_cyclic {m : ℕ} (p : Bool) (x : (staircaseCyclic m).toSubmodule) :
    wordProject _ _ p x.val ∈ (signedCyclic m p).toSubmodule := by
  refine ⟨?_,Module.End.mem_eigenspace_iff.mpr (wordProject_eigen p x.val)⟩
  exact (staircaseCyclic m).toSubmodule.add_mem x.property
    ((staircaseCyclic m).toSubmodule.smul_mem _ (pairFlip_mem_cyclic m x.property))

private def cyclicSignedProject (m : ℕ) (p : Bool) : Representation.IntertwiningMap
    (staircaseCyclic m).toRepresentation (signedCyclic m p).toRepresentation where
  toLinearMap := ((wordProject _ _ p).toLinearMap.comp (staircaseCyclic m).toSubmodule.subtype).codRestrict _
    (wordProject_cyclic p)
  isIntertwining' g := by
    apply LinearMap.ext; intro x; apply Subtype.ext; exact LinearMap.congr_fun ((wordProject _ _ p).isIntertwining' g) x.val

private lemma wordProject_ne_zero {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) (hx : x ≠ 0)
    (ho : dotProduct (pairFlip n d x) (star x) = 0) : wordProject n d p x ≠ 0 := by
  intro h; apply hx
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  apply dotProduct_self_star_eq_zero.mp
  have hz := congrArg (fun y : WordSpace n (d*d) => dotProduct y (star x)) h
  simpa only [wordProject_apply, add_dotProduct, smul_dotProduct, ho, smul_zero, add_zero,
    zero_dotProduct] using hz

/-- The specified Specht occurs in the particular signed *cyclic* orbit, not just
the ambient Specht-square eigenspace. -/
def HasSignedCyclic {m : ℕ} {μ : YoungDiagram} (t : Tableau (staircase m).card μ) (p : Bool) : Prop :=
  ∃ f : Representation.IntertwiningMap (spechtRep t) (signedCyclic m p).toRepresentation, f ≠ 0

theorem HasSignedCyclic.ambient {m : ℕ} {μ : YoungDiagram} {t : Tableau (staircase m).card μ} {p : Bool}
    (h : HasSignedCyclic t p) : 0 < signedMultiplicity (stairTableau m) t p := by
  obtain ⟨f,hf⟩ := h; exact signedMultiplicity_of_cyclic t p f hf

/-- Genuine double cyclic support follows from one orthogonal nonzero vector in the
image of the *same* ordinary intertwiner. -/
theorem signed_cyclic_of_orthogonal {m : ℕ} {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (f : Representation.IntertwiningMap (spechtRep t) (staircaseCyclic m).toRepresentation)
    (x : Specht t) (hx : (f x).val ≠ 0)
    (ho : dotProduct (pairFlip _ _ (f x).val) (star (f x).val) = 0) :
    HasSignedCyclic t true ∧ HasSignedCyclic t false := by
  have P (p : Bool) : HasSignedCyclic t p := by
    refine ⟨(cyclicSignedProject m p).comp f,?_⟩
    intro h
    apply wordProject_ne_zero p (f x).val hx ho
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  exact ⟨P true,P false⟩

/-- Ordinary occurrence gives at least one sign in the actual cyclic orbit. -/
theorem either_signed_cyclic {m : ℕ} {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (f : Representation.IntertwiningMap (spechtRep t) (staircaseCyclic m).toRepresentation) (hf : f ≠ 0) :
    HasSignedCyclic t true ∨ HasSignedCyclic t false := by
  by_cases hp : (cyclicSignedProject m true).comp f = 0
  · right
    refine ⟨(cyclicSignedProject m false).comp f,?_⟩
    intro hm; apply hf
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x; apply Subtype.ext; funext w
    have H := congrArg (fun y : (signedCyclic m true).toSubmodule => y.val w) (DFunLike.congr_fun hp x)
    have J := congrArg (fun y : (signedCyclic m false).toSubmodule => y.val w) (DFunLike.congr_fun hm x)
    change wordProject _ _ true (f x).val w = 0 at H
    change wordProject _ _ false (f x).val w = 0 at J
    simp only [wordProject_apply,flipSign,ite_true,Bool.false_eq_true,ite_false,one_smul,neg_one_smul,
      Pi.add_apply,Pi.neg_apply] at H J
    change (f x).val w = 0
    linear_combination (H+J)/2
  · exact Or.inl ⟨_,hp⟩

/-- The physical Specht square also has both target types under the same test. -/
theorem both_signed_of_orthogonal {m : ℕ} {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (f : Representation.IntertwiningMap (spechtRep t) (staircaseCyclic m).toRepresentation)
    (x : Specht t) (hx : (f x).val ≠ 0)
    (ho : dotProduct (pairFlip _ _ (f x).val) (star (f x).val) = 0) :
    0 < signedMultiplicity (stairTableau m) t true ∧ 0 < signedMultiplicity (stairTableau m) t false := by
  have H := signed_cyclic_of_orthogonal t f x hx ho
  exact ⟨H.1.ambient,H.2.ambient⟩

#print axioms signed_cyclic_of_orthogonal
#print axioms either_signed_cyclic
#print axioms both_signed_of_orthogonal
end
end KiwiLean.S0047
