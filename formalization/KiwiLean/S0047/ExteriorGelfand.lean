import KiwiLean.S0047.MatrixCoefficient
import KiwiLean.S0047.PairReversal
import KiwiLean.S0047.SignedSpecht
import OAI.RepresentationTheory.Saxl.SpechtDuality

/-! No alternating tensor can be fixed by a strong-inversion subgroup in an orthogonal
complex irreducible. Applied to the row stabilizer this tests genuine Specht constituents. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Module.Finite ℂ V] in
private lemma coeff_flip (ρ : Representation ℂ G V) (B : V ≃ₗ[ℂ] Module.Dual ℂ V)
    (hs : ∀ x y, B x y = B y x) (hi : ∀ g x y, B (ρ g x) y = B x (ρ g⁻¹ y))
    (g : G) (z : V ⊗[ℂ] V) :
    tensorPair B (ρ g) (TensorProduct.comm ℂ _ _ z) = tensorPair B (ρ g⁻¹) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simpa only [TensorProduct.comm_tmul,tensorPair_tmul] using (hs y (ρ g x)).trans (hi g x y)
  | add z w hz hw => simp only [map_add,hz,hw]

omit [Module.Finite ℂ V] in
private lemma coeff_conjugate (ρ : Representation ℂ G V) (B : V ≃ₗ[ℂ] Module.Dual ℂ V)
    (hi : ∀ g x y, B (ρ g x) y = B x (ρ g⁻¹ y)) (g h : G) (z : V ⊗[ℂ] V) :
    tensorPair B (ρ g) ((ρ.tprod ρ) h z) = tensorPair B (ρ (h⁻¹ * g * h)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Representation.tprod_apply,TensorProduct.map_tmul,tensorPair_tmul,map_mul,Module.End.mul_apply,hi]
  | add z w hz hw => simp only [map_add,hz,hw]

/-- Gelfand's inversion criterion for the actual alternating tensor sector. -/
theorem exterior_fixed_eq_zero (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (B : V ≃ₗ[ℂ] Module.Dual ℂ V) (hs : ∀ x y, B x y = B y x)
    (hi : ∀ g x y, B (ρ g x) y = B x (ρ g⁻¹ y))
    (z : V ⊗[ℂ] V) (hflip : TensorProduct.comm ℂ V V z = (-1:ℂ) • z)
    (hrev : ∀ g : G, ∃ h : G, (ρ.tprod ρ) h z = z ∧ h⁻¹ * g * h = g⁻¹) : z = 0 := by
  apply matrix_coeff_separates ρ B hs
  intro g
  obtain ⟨h,hfix,hinv⟩ := hrev g
  have H := coeff_conjugate ρ B hi g h z
  rw [hfix,hinv] at H
  have J := coeff_flip ρ B hs hi g z
  rw [hflip,map_smul,smul_eq_mul,neg_one_mul,←H] at J
  exact CharZero.neg_eq_self_iff.mp J

private lemma fixed_tabloid {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    ∃ x : Specht t, x ≠ 0 ∧ ∀ g : Equiv.Perm (Fin n), rowWord t ∘ g = rowWord t → spechtRep t g x = x := by
  classical
  let S := spechtSub t
  have hs : ∀ u ∈ S.toSubmodule, star u ∈ S.toSubmodule := fun _ h => cyclic_star _ (polytabloid_real t) h
  let P := subrepProject S hs
  let w : WordSpace n (μ.colLen 0) := Pi.single (rowWord t) (1:ℂ)
  refine ⟨P w,?_,?_⟩
  · intro hz
    have H := subrepProject_pair S hs w ⟨polytabloid t,mem_cyclic _ _⟩
    change dotProduct (P w).val (polytabloid t) = _ at H
    rw [hz] at H
    change dotProduct (0 : WordSpace n _) (polytabloid t) = dotProduct (Pi.single (rowWord t) 1) (polytabloid t) at H
    simp [dotProduct,Pi.single_apply,polytabloid_rowWord] at H
  · intro g hg
    have hw : w = wordRep n _ g w := by
      change Pi.single (rowWord t) 1 = wordRep n _ g (Pi.single (rowWord t) 1)
      rw [wordRep_single]
      congr 1; funext i
      simpa using congrFun hg (g⁻¹ i)
    exact (LinearMap.congr_fun (P.isIntertwining' g) w).symm.trans (congrArg P hw.symm)

private lemma irreducible_image_ne_zero {K X Y : Type*} [Group K] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ K X) (σ : Representation ℂ K Y)
    [Representation.IsIrreducible ρ] (F : Representation.IntertwiningMap ρ σ) (hF : F ≠ 0)
    (x : X) (hx : x ≠ 0) : F x ≠ 0 := by
  intro H
  exact hx (((Representation.IsIrreducible.injective_or_eq_zero F).resolve_right hF) (H.trans (map_zero F).symm))

/-- Inverting every group element by a row-stabilizer element forbids the target from
the exterior square of every actual source Specht, independently of its shape. -/
theorem exterior_zero_of_row_reversals {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (ht : ∀ g : Equiv.Perm (Fin n), ∃ h : Equiv.Perm (Fin n),
      rowWord t ∘ h = rowWord t ∧ h⁻¹ * g * h = g⁻¹) :
    signedMultiplicity a t false = 0 := by
  classical
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨F,hF⟩ := (signedMultiplicity_pos_iff a t false).mp hpos
  let := specht_irreducible t
  let := specht_irreducible a
  obtain ⟨x,hx,hfix⟩ := fixed_tabloid t
  let z := (F x).val
  let R := (spechtRep a).tprod (spechtRep a)
  let E : Subrepresentation R := signedSquare (spechtRep a) false
  let inc : Representation.IntertwiningMap E.toRepresentation R := {
    toLinearMap := E.toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  let T := inc.comp F
  have hT : T ≠ 0 := by
    intro he; apply hF
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v; apply Subtype.ext
    exact DFunLike.congr_fun he v
  have Hz : z ≠ 0 :=
    @irreducible_image_ne_zero.{0,0,0} (Equiv.Perm (Fin n)) (Specht t) (Specht a ⊗[ℂ] Specht a)
      _ _ _ _ _ (spechtRep t) R (specht_irreducible t) T hT x hx
  apply Hz
  let B := (spechtSelfDual a).toLinearEquiv
  have hB (x y : Specht a) : B x y = B y x := dotProduct_comm x.val y.val
  have hmove (g) (x y : Specht a) : B (spechtRep a g x) y = B x (spechtRep a g⁻¹ y) :=
    wordPair_move g x.val y.val
  apply exterior_fixed_eq_zero (spechtRep a) B hB hmove z
  · have H := Module.End.mem_eigenspace_iff.mp (F x).property
    change TensorProduct.comm ℂ _ _ (F x).val = flipSign ℂ false • (F x).val at H
    exact H
  · intro g
    obtain ⟨h,hh,hinv⟩ := ht g
    refine ⟨h,?_,hinv⟩
    exact congrArg Subtype.val ((LinearMap.congr_fun (F.isIntertwining' h) x).symm.trans
      (congrArg F (hfix h hh)))

#print axioms exterior_zero_of_row_reversals
end
end KiwiLean.S0047
