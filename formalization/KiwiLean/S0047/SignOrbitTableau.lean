import KiwiLean.S0047.SignOrbitSupport
import OAI.RepresentationTheory.Saxl.TableauTransport

/-! The sign-isotypic exchange tensor of a self-conjugate Specht, built by projecting
two actual transverse tableau singletons. Its physical flip is the sign of tableau
transposition, and its nonvanishing is proved in the ambient word model. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private lemma same_right {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (P : Representation.IntertwiningMap ρ ρ)
    (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H] (x y : V) (hx : ∀ h : H, ρ h.val x = x)
    (hy : P (∑ h : H, signC h.val • ρ h.val y) = ∑ h : H, signC h.val • ρ h.val y) :
    signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] P y) = signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y) := by
  apply (TensorProduct.comm ℂ V V).injective
  have E (a b : V) : TensorProduct.comm ℂ V V (signOrbit (ρ.tprod ρ) (a ⊗ₜ[ℂ] b)) =
      signOrbit (ρ.tprod ρ) (b ⊗ₜ[ℂ] a) := by simp [signOrbit]
  rw [E,E]
  exact signed_orbit_same_left ρ P H y x hx hy

private def incl {n d : ℕ} (S : Subrepresentation (wordRep n d)) :
    Representation.IntertwiningMap S.toRepresentation (wordRep n d) where
  toLinearMap := S.toSubmodule.subtype
  isIntertwining' _ := rfl

private lemma incl_project_fix {n d : ℕ} (S : Subrepresentation (wordRep n d))
    (hs : ∀ x ∈ S.toSubmodule, star x ∈ S.toSubmodule) (x : WordSpace n d) (hx : x ∈ S.toSubmodule) :
    ((incl S).comp (subrepProject S hs)) x = x := by
  let z : S.toSubmodule := ⟨x,hx⟩
  exact congrArg Subtype.val ((subrepSelfDual S hs).symm_apply_apply z)

private lemma single_fix_of_word {n d : ℕ} (r : Fin n → Fin d) (g : Equiv.Perm (Fin n)) (hg : r ∘ g = r) :
    wordRep n d g (Pi.single r 1) = Pi.single r 1 := by
  rw [wordRep_single]
  congr 1; funext i; simpa using (congrFun hg (g⁻¹ i)).symm

/-- A nonzero vector of the *actual* Specht tensor square transforms by the sign
character and its flip is the sign of the physical transposition of tableau positions. -/
theorem self_conjugate_sign_vector {n : ℕ} {μ : YoungDiagram} (hμ : μ.transpose = μ) (t : Tableau n μ) :
    ∃ z : Specht t ⊗[ℂ] Specht t, z ≠ 0 ∧
      (∀ g, ((spechtRep t).tprod (spechtRep t)) g z = signC g • z) ∧
      TensorProduct.comm ℂ _ _ z = signC (transposeLabels hμ t) • z := by
  classical
  let w := transposeLabels hμ t
  let t' : Tableau n μ := w.trans t
  let r := rowWord t
  let s := rowWord t'
  have hi := transposeLabels_involutive hμ t
  have hw : w⁻¹=w := by apply Equiv.ext; intro i; apply w.injective; exact (w.apply_symm_apply i).trans (hi i).symm
  have hrow (i) : (s i).val = (t i).val.2 := congrArg Prod.fst (transposeLabels_apply hμ t i)
  have hcol (i) : (t' i).val.2 = (r i).val := congrArg Prod.snd (transposeLabels_apply hμ t i)
  have transverse : Function.Injective fun i => (r i,s i) := by
    intro i j e
    apply t.injective; apply Subtype.ext; apply Prod.ext
    · exact congrArg Fin.val (congrArg Prod.fst e)
    · exact (hrow i).symm.trans ((congrArg Fin.val (congrArg Prod.snd e)).trans (hrow j))
  let ρ := wordRep n (μ.colLen 0)
  let X : WordSpace n (μ.colLen 0) := Pi.single r 1
  let Y : WordSpace n (μ.colLen 0) := Pi.single s 1
  let S := spechtSub t
  have hs : ∀ z ∈ S.toSubmodule, star z ∈ S.toSubmodule := fun _ h => cyclic_star _ (polytabloid_real t) h
  let P := subrepProject S hs
  let Q : Representation.IntertwiningMap ρ ρ := (incl S).comp P
  have hxw : ρ w X = Y := by
    change wordRep n _ w (Pi.single r 1) = Pi.single s 1
    rw [wordRep_single,hw]; rfl
  have hyw : ρ w Y = X := by
    change wordRep n _ w (Pi.single s 1) = Pi.single r 1
    rw [wordRep_single,hw]
    congr 1; funext i; change r (w (w i)) = r i; rw [hi]
  let Z := signOrbit ((spechtRep t).tprod (spechtRep t)) (P X ⊗ₜ[ℂ] P Y)
  refine ⟨Z,?_,signOrbit_eigen ((spechtRep t).tprod (spechtRep t)) (P X ⊗ₜ[ℂ] P Y),flip_signOrbit (spechtRep t) (P X) (P Y) w
    ((LinearMap.congr_fun (P.isIntertwining' w) X).symm.trans (congrArg P hxw))
    ((LinearMap.congr_fun (P.isIntertwining' w) Y).symm.trans (congrArg P hyw))⟩
  let : Fintype (columnGroup t) := Fintype.ofFinite _
  let : Fintype (columnGroup t') := Fintype.ofFinite _
  have fY (h : columnGroup t) : ρ h.val Y = Y := by
    apply single_fix_of_word s; funext i; apply Fin.ext
    exact (hrow _).trans ((h.property i).trans (hrow i).symm)
  have fX (h : columnGroup t') : ρ h.val X = X := by
    apply single_fix_of_word r; funext i; apply Fin.ext
    exact (hcol _).symm.trans ((h.property i).trans (hcol i))
  have pX : Q (∑ h : columnGroup t, signC h.val • ρ h.val X) = ∑ h : columnGroup t, signC h.val • ρ h.val X :=
    incl_project_fix S hs (polytabloid t) (mem_cyclic _ _)
  have pY : Q (∑ h : columnGroup t', signC h.val • ρ h.val Y) = ∑ h : columnGroup t', signC h.val • ρ h.val Y :=
    incl_project_fix S hs (polytabloid t') (polytabloid_mem_all t t')
  have E₁ := signed_orbit_same_left ρ Q (columnGroup t) X Y fY pX
  have E₂ := same_right ρ Q (columnGroup t') (Q X) Y (fun h =>
    (LinearMap.congr_fun (Q.isIntertwining' h.val) X).symm.trans (congrArg Q (fX h))) pY
  have E₃ := signOrbit_equivariant ((incl S).tensor (incl S)) (P X ⊗ₜ[ℂ] P Y)
  change (incl S).tensor (incl S) Z = signOrbit (ρ.tprod ρ) (Q X ⊗ₜ[ℂ] Q Y) at E₃
  intro hz; rw [hz,map_zero] at E₃
  exact signOrbit_singletons_ne_zero r s transverse (E₃.trans (E₂.trans E₁)).symm

#print axioms self_conjugate_sign_vector
end
end KiwiLean.S0047
