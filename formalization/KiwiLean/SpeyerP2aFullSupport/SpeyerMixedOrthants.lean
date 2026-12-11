module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedSlope
public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeTransport
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTransferBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Filter Set
open scoped BigOperators Topology MonoidAlgebra Classical
variable {G I : Type*} [CommGroup G] [Fintype I] [DecidableEq I]

noncomputable def expCharacter (L : Additive G →+ ℝ) (t : ℝ) : G →* ℝ where
  toFun g := Real.exp (t * L (Additive.ofMul g))
  map_one' := by change Real.exp (t*L 0)=1; simp
  map_mul' x y := by
    change Real.exp (t*L (Additive.ofMul x+Additive.ofMul y)) = _
    rw [map_add,mul_add,Real.exp_add]

noncomputable def expLattice (L : Additive G →+ ℝ) (t : ℝ) : ℚ[G] →+* ℝ :=
  MonoidAlgebra.liftNCRingHom (algebraMap ℚ ℝ) (expCharacter L t) (fun _ _ => Commute.all _ _)

@[simp] theorem expLattice_char (L : Additive G →+ ℝ) (t : ℝ) (g : G) :
    expLattice L t (characterG g) = Real.exp (t * L (Additive.ofMul g)) := by
  rw [expLattice,characterG,MonoidAlgebra.liftNCRingHom_single,map_one,one_mul]
  rfl

theorem expLattice_root_ne (L : Additive G →+ ℝ) (t : ℝ) (ht : t ≠ 0) (g : G)
    (hg : L (Additive.ofMul g) ≠ 0) : expLattice L t (rootDifference g) ≠ 0 := by
  rw [rootDifference,map_sub,map_one,expLattice_char,sub_ne_zero]
  intro H
  exact mul_ne_zero ht hg (Real.exp_injective (H.symm.trans Real.exp_zero.symm))

noncomputable def translateWitness (φ : ℚ[G] →+* ℝ) (g : G)
    {f : G → ℚ} (W : EvalWitness etaLattice φ f) :
    EvalWitness etaLattice φ (characterG g • f) where
  den := W.den
  num := characterG g * W.num
  regular := W.regular
  certificate := by
    rw [←mul_smul,mul_comm,mul_smul,W.certificate, ←map_smul]
    rfl

theorem translateWitness_value (φ : ℚ[G] →+* ℝ) (g : G)
    {f : G → ℚ} (W : EvalWitness etaLattice φ f) :
    (translateWitness φ g W).value = φ (characterG g)*W.value := by
  simp [translateWitness,EvalWitness.value,mul_div_assoc]

noncomputable abbrev orthantTerm (c : AxisGroup I ≃* G) (g : G) : G → ℚ :=
  characterG g • latticeExtend c.toMonoidHom (axisIndicator (I:=I) ∅)

theorem orthantTerm_eval (L : Additive G →+ ℝ) (t : ℝ) (ht : t ≠ 0)
    (c : AxisGroup I ≃* G) (g : G) (hn : ∀ i, L (Additive.ofMul (c (axisGen i))) ≠ 0) :
    ∃ W : EvalWitness etaLattice (expLattice L t) (orthantTerm c g),
      W.value = Real.exp (t*L (Additive.ofMul g)) /
        (∏ i : I, (1-Real.exp (t*L (Additive.ofMul (c (axisGen i)))))) := by
  let φ := expLattice L t
  let j := c.toMonoidHom
  have E (i : I) : MonoidAlgebra.mapDomainRingHom ℚ j (rootDifference (axisGen i)) =
      rootDifference (c (axisGen i)) := by
    rw [rootDifference,map_sub,map_one,rootDifference,characterG,characterG]
    exact congrArg (1-·) (MonoidAlgebra.mapDomain_single (f:=j))
  let ψ := φ.comp (MonoidAlgebra.mapDomainRingHom ℚ j)
  have he (i : I) : ψ (rootDifference (axisGen i)) ≠ 0 := by
    change φ (MonoidAlgebra.mapDomainRingHom ℚ j (rootDifference (axisGen i))) ≠ 0
    rw [E]
    exact expLattice_root_ne L t ht _ (hn i)
  let W₀ := orthantWitness ψ he
  let W := extendEval j c.injective φ W₀
  refine ⟨translateWitness φ g W,?_⟩
  rw [translateWitness_value]
  have hw : W.value = W₀.value := rfl
  rw [hw]
  change φ (characterG g) * (orthantWitness ψ he).value = _
  rw [orthantWitness_value]
  have H (i : I) : ψ (rootDifference (axisGen i)) =
      1-Real.exp (t*L (Additive.ofMul (c (axisGen i)))) := by
    change φ (MonoidAlgebra.mapDomainRingHom ℚ j (rootDifference (axisGen i))) = _
    rw [E, rootDifference, map_sub, map_one]
    exact congrArg (1-·) (expLattice_char L t _)
  simp only [H,φ,expLattice_char,div_eq_mul_inv]

#print axioms orthantTerm_eval
end KiwiLean.Speyer.Structure
