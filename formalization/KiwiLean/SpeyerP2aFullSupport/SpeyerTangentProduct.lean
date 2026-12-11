module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeProduct
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentLaurent
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped MonoidAlgebra
variable {V W G H K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [CommGroup G] [CommGroup H] [Field K]

theorem tangent_step_down {S : Set V} (hS : Convex ℝ S) {p v : V}
    (hp : p∈S) {a b : ℝ} (hb : 0<b) (ha : 0≤a) (hab : a≤b) (h : p+b • v∈S) :
    p+a • v∈S := by
  have K := hS.add_smul_sub_mem hp h (t:=a/b)
    ⟨div_nonneg ha hb.le, (div_le_iff₀ hb).mpr (by simpa using hab)⟩
  have E : p+b • v - p = b • v := by abel
  rwa [E,smul_smul,div_mul_cancel₀ _ hb.ne'] at K

theorem tangentAt_prod {S : Set V} {T : Set W} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (p : V) (q : W) :
    tangentAt (S ×ˢ T) (p,q) = tangentAt S p ×ˢ tangentAt T q := by
  ext x
  rcases x with ⟨v,w⟩
  constructor
  · rintro ⟨⟨hp,hq⟩,a,ha,hv,hw⟩
    exact ⟨⟨hp,a,ha,hv⟩,⟨hq,a,ha,hw⟩⟩
  · rintro ⟨⟨hp,a,ha,hv⟩,⟨hq,b,hb,hw⟩⟩
    let d := min a b
    have hd : 0<d := lt_min ha hb
    exact ⟨⟨hp,hq⟩,d,hd,
      tangent_step_down hS hp ha hd.le (min_le_left _ _) hv,
      tangent_step_down hT hq hb hd.le (min_le_right _ _) hw⟩

omit [CommGroup G] [CommGroup H] in
theorem tangentLattice_prod (embG : G → V) (embH : H → W)
    {S : Set V} {T : Set W} (hS : Convex ℝ S) (hT : Convex ℝ T) (p : V) (q : W) :
    tangentLattice (fun x : G×H => (embG x.1,embH x.2)) (S ×ˢ T) (p,q) =
      crossLattice (tangentLattice embG S p) (tangentLattice embH T q) := by
  funext x
  have E : (embG x.1,embH x.2) ∈ tangentAt (S ×ˢ T) (p,q) ↔
      embG x.1 ∈ tangentAt S p ∧ embH x.2 ∈ tangentAt T q := by rw [tangentAt_prod hS hT]; rfl
  by_cases a : embG x.1∈tangentAt S p <;> by_cases b : embH x.2∈tangentAt T q <;>
    simp [tangentLattice,indicator,crossLattice,E,a,b]

noncomputable def tangentProdEval (embG : G → V) (embH : H → W)
    {S : Set V} {T : Set W} (hS : Convex ℝ S) (hT : Convex ℝ T) (p : V) (q : W)
    (φ : ℚ[G×H] →+* K)
    (A : EvalWitness etaLattice (φ.comp latticeLeft) (tangentLattice embG S p))
    (B : EvalWitness etaLattice (φ.comp latticeRight) (tangentLattice embH T q)) :
    EvalWitness etaLattice φ
      (tangentLattice (fun x : G×H => (embG x.1,embH x.2)) (S ×ˢ T) (p,q)) :=
  (crossEval φ A B).congr (tangentLattice_prod embG embH hS hT p q).symm

theorem tangentProdEval_value (embG : G → V) (embH : H → W)
    {S : Set V} {T : Set W} (hS : Convex ℝ S) (hT : Convex ℝ T) (p : V) (q : W)
    (φ : ℚ[G×H] →+* K)
    (A : EvalWitness etaLattice (φ.comp latticeLeft) (tangentLattice embG S p))
    (B : EvalWitness etaLattice (φ.comp latticeRight) (tangentLattice embH T q)) :
    (tangentProdEval embG embH hS hT p q φ A B).value = A.value*B.value := by
  rw [tangentProdEval,EvalWitness.value_congr,crossEval_value]

#print axioms tangentProdEval_value
end KiwiLean.Speyer.Structure
