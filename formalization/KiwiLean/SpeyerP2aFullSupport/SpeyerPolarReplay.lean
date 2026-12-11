module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentLaurent

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped MonoidAlgebra
variable {G K V : Type*} [CommGroup G] [Field K] [AddCommGroup V] [Module ℝ V]

def polarAddRay (S : Set V) (u : V) : Set V := {x | ∃ t : ℝ, 0 ≤ t ∧ x - t • u ∈ S}
def polarAddLine (S : Set V) (u : V) : Set V := {x | ∃ t : ℝ, x - t • u ∈ S}

theorem polar_union (S : Set V) (u : V) (x : V) :
    x ∈ polarAddRay S u ∨ x ∈ polarAddRay S (-u) ↔ x ∈ polarAddLine S u := by
  constructor
  · rintro (⟨t,_,ht⟩ | ⟨t,_,ht⟩)
    · exact ⟨t,ht⟩
    · exact ⟨-t,by simpa only [neg_smul,smul_neg] using ht⟩
  · rintro ⟨t,ht⟩
    by_cases h : 0 ≤ t
    · exact Or.inl ⟨t,h,ht⟩
    · exact Or.inr ⟨-t,by linarith,by simpa only [neg_smul,smul_neg,neg_neg] using ht⟩

theorem polar_inter (S : Set V) (hS : Convex ℝ S) (u x : V) :
    x ∈ polarAddRay S u ∧ x ∈ polarAddRay S (-u) ↔ x ∈ S := by
  constructor
  · rintro ⟨⟨a,ha,hA⟩,⟨b,hb,hB⟩⟩
    by_cases hzero : a+b=0
    · have h : a=0 := by linarith
      simpa [h] using hA
    have hab : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hzero)
    let t := a/(a+b)
    have ht0 : 0 ≤ t := div_nonneg ha hab.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith)
    have H := hS.add_smul_sub_mem hA hB (t:=t) ⟨ht0,ht1⟩
    change x-a•u+t•((x-b•(-u))-(x-a•u)) ∈ S at H
    have hdiff : (x-b•(-u))-(x-a•u) = (a+b)•u := by rw [smul_neg,add_smul]; abel
    rw [hdiff,smul_smul,show t*(a+b)=a from div_mul_cancel₀ _ hzero,
      sub_add_cancel] at H
    exact H
  · intro h
    exact ⟨⟨0,le_rfl,by simpa using h⟩,⟨0,le_rfl,by simpa using h⟩⟩

theorem polarIndicator (S : Set V) (hS : Convex ℝ S) (u x : V) :
    indicator S x = indicator (polarAddRay S u) x + indicator (polarAddRay S (-u)) x -
      indicator (polarAddLine S u) x := by
  by_cases ha : x ∈ polarAddRay S u <;> by_cases hb : x ∈ polarAddRay S (-u)
  all_goals
    have hs := polar_inter S hS u x
    have hl := polar_union S u x
    simp [ha,hb] at hs hl
    norm_num [indicator,ha,hb,hs,hl]

theorem polar_periodic (S : Set V) (u x : V) :
    x ∈ polarAddLine S u ↔ x-u ∈ polarAddLine S u := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t-1,?_⟩
    simpa only [sub_smul,one_smul,sub_sub_eq_add_sub,sub_add_cancel,add_sub_cancel_left] using ht
  · rintro ⟨t,ht⟩
    refine ⟨t+1,?_⟩
    rw [show x-(t+1)•u=x-u-t•u by rw [add_smul,one_smul]; abel]
    exact ht

noncomputable def polarLattice (e : Additive G →+ V) (S : Set V) : G → ℚ :=
  fun x => indicator S (e (Additive.ofMul x))

theorem polarEval (e : Additive G →+ V) (φ : ℚ[G] →+* K)
    (S : Set V) (hS : Convex ℝ S) (g : G) (hg : φ (rootDifference g) ≠ 0)
    (A : EvalWitness etaLattice φ (polarLattice e (polarAddRay S (e (Additive.ofMul g)))))
    (B : EvalWitness etaLattice φ (polarLattice e (polarAddRay S (-(e (Additive.ofMul g)))))) :
    ∃ C : EvalWitness etaLattice φ (polarLattice e S), C.value = A.value + B.value := by
  let u := e (Additive.ofMul g)
  let L := polarLattice e (polarAddLine S u)
  have hp (x : G) : L x = L (g⁻¹*x) := by
    change indicator _ (e (Additive.ofMul x)) = indicator _ (e (Additive.ofMul (g⁻¹*x)))
    have hh : e (Additive.ofMul (g⁻¹*x)) = e (Additive.ofMul x)-u := by
      change e (-Additive.ofMul g+Additive.ofMul x) = _
      rw [map_add,map_neg]
      dsimp [u]
      abel
    rw [hh]
    have hi := polar_periodic S u (e (Additive.ofMul x))
    by_cases H : e (Additive.ofMul x) ∈ polarAddLine S u
    · simp [indicator,H,hi.mp H]
    · have H' : e (Additive.ofMul x) - u ∉ polarAddLine S u := fun hx => H (hi.mpr hx)
      simp [indicator,H,H']
  let Z := periodicEval φ L g hp hg
  have heq : polarLattice e (polarAddRay S u) + polarLattice e (polarAddRay S (-u)) + (-L)
      = polarLattice e S := by
    funext x
    simpa only [Pi.add_apply,Pi.neg_apply,L,polarLattice,sub_eq_add_neg] using
      (polarIndicator S hS u (e (Additive.ofMul x))).symm
  refine ⟨((A.add B).add Z.neg).congr heq,?_⟩
  rw [EvalWitness.value_congr,EvalWitness.value_add,EvalWitness.value_add,EvalWitness.value_neg]
  simp [Z,periodicEval_value]

#print axioms polarEval
end KiwiLean.Speyer.Structure
