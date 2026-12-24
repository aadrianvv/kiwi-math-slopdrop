import KiwiLean.S0047.CriticalHookPieriShapes
import KiwiLean.S0047.CriticalHookOrdinaryAlgebra

/-! Promotion of a *single ordinary irreducible-character* Pieri calculation to
both true exchange sectors of the square. No sign-sensitive branching input is needed. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def weightedBlock {N r : ℕ} (h : r≤N) : (PermN N→ℂ) →ₗ[ℂ] ℂ where
  toFun f := chiAvg (fun u=>f (block h u)*lineWeight true u.1)
  map_add' f g := by simp [chiAvg,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by simp [chiAvg,Finset.mul_sum,mul_assoc,mul_left_comm]

def hookCoeff {N r : ℕ} (h : r<N) : (PermN N→ℂ) →ₗ[ℂ] ℂ :=
  charFunctional (spechtCharacter (conjugateHook N r h)).val

def pieriDual {N r : ℕ} (h : r<N) : (PermN N→ℂ) →ₗ[ℂ] ℂ :=
  hookCoeff h + if r=0 then 0 else hookCoeff ((Nat.sub_le r 1).trans_lt h)

def IrrepPieri {N r : ℕ} (h : r<N) : Prop := ∀q : Nat.Partition N,
  weightedBlock h.le (spechtCharacter q).val =
    (if q=conjugateHook N r h then (1:ℂ) else 0)+
      (if r=0 then 0 else if q=conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h) then 1 else 0)

lemma class_pieri {N r : ℕ} {h : r<N} (H : IrrepPieri h) (F : classFunctions N) :
    weightedBlock h.le F.val = pieriDual h F.val := by
  have B : F ∈ Submodule.span ℂ (Set.range (spechtCharacter (n:=N))) := by
    rw [spechtCharacter_span];trivial
  induction B using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩:=hx
    rw [H q]
    unfold pieriDual hookCoeff
    by_cases z:r=0 <;> simp [z,spechtCharacter_orthonormal]
  | zero=>simp
  | add x y _ _ ix iy=>simpa only [Submodule.coe_add,map_add] using congrArg₂ (·+·) ix iy
  | smul a x _ ix=>simpa only [Submodule.coe_smul,map_smul] using congrArg (a • ·) ix

def sectorCharacter (m : ℕ) (p : Bool) : classFunctions (staircase m).card :=
  by
  let ρ:=spechtRep (stairTableau m)
  refine ⟨fun g=>(2:ℂ)⁻¹*(ρ.character g ^2+flipSign ℂ p*ρ.character (g^2)),?_⟩
  intro g j eq
  obtain ⟨k,rfl⟩:=isConj_iff.mp (isConj_of_permPartition_eq eq)
  have e : (k*g*k⁻¹)^2=k*g^2*k⁻¹ := by simp [pow_two,mul_assoc]
  simp only [e,Representation.char_conj]

lemma restricted_signed_test {m r : ℕ} (h : r≤(staircase m).card) (p : Bool) :
    (restrictedRank m r h p:ℂ)=weightedBlock h (sectorCharacter m p).val := by
  let : Invertible (Nat.card (PermN ((staircase m).card-r) × PermN r):ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have eval (u : PermN ((staircase m).card-r) × PermN r) :
      (restrictedLine ((staircase m).card-r) r).character u⁻¹=lineWeight true u.1 :=
    (line_character true u.1⁻¹).trans (line_inverse true u.1)
  unfold restrictedRank
  rw [signedSquare_intertwining_rank]
  change _ = (Nat.card (PermN ((staircase m).card-r) × PermN r):ℂ)⁻¹*
    ∑g,((2:ℂ)⁻¹*((spechtRep (stairTableau m)).character (block h g)^2+
      flipSign ℂ p*(spechtRep (stairTableau m)).character ((block h g)^2)))*lineWeight true g.1
  congr 1; apply Finset.sum_congr rfl;intro g _
  rw [eval,←map_pow]
  rfl

lemma hook_coeff_rank {m r : ℕ} (h : r<(staircase m).card) (p : Bool) :
    hookCoeff h (sectorCharacter m p).val = (hookRank m r p:ℂ) := by
  let : Invertible (Nat.card (PermN (staircase m).card):ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hookRank,dite_eq_left h]
  exact (signedSquare_intertwining_rank (V:=Specht (stairTableau m))
    (W:=Specht (partitionTableau (conjugateHook _ r h))) (spechtRep (stairTableau m))
    (spechtRep (partitionTableau (conjugateHook _ r h))) p).symm

theorem hook_pieri_from_irreps {m : ℕ} (hm : 1≤m)
    (H : ∀r (hr:r<m),IrrepPieri (level_bound hm hr)) : HookPieri m hm := by
  intro r hr p
  let h:=level_bound hm hr
  have T:=class_pieri (H r hr) (sectorCharacter m p)
  rw [←restricted_signed_test] at T
  unfold pieriDual at T
  by_cases z:r=0
  · rw [ite_eq_left z] at T ⊢
    simp only [hook_coeff_rank,add_zero] at T
    exact_mod_cast T
  · rw [ite_eq_right z] at T ⊢
    simp only [LinearMap.add_apply,hook_coeff_rank] at T
    exact_mod_cast T

#print axioms class_pieri
#print axioms hook_pieri_from_irreps
end
end KiwiLean.S0047.CriticalHook
