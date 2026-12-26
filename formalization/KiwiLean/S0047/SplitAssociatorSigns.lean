import KiwiLean.S0047.SplitAssociatorSectors
import KiwiLean.S0047.SplitAssociatorEnergy

/-! Quadrant characters are applied to the original target / original Specht
shape. No new semisimple category or classification of alternating modules. -/
namespace KiwiLean.S0047.Assoc
open OAI.Saxl Equiv Equiv.Perm Module LinearMap
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private def dot {G : Type*} [Group G] [Fintype G] (w : G→ℂ) : (G→ℂ)→ₗ[ℂ]ℂ where
  toFun x:=(Nat.card G:ℂ)⁻¹*∑g,x g*w g⁻¹
  map_add' x y:=by simp [Finset.sum_add_distrib,add_mul,mul_add]
  map_smul' c x:=by simp [Finset.mul_sum,mul_assoc,mul_left_comm]

private theorem rank_dot {G U W : Type*} [Group G] [Fintype G] [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G U) (τ : Representation ℂ G W) :
    dot τ.character σ.character=(finrank ℂ (Representation.IntertwiningMap τ σ):ℂ) := by
  let _ : Invertible (Nat.card G:ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ σ

private theorem dot_sign_transpose {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (f:Perm (Fin n)→ℂ) :
    dot (spechtRep t).character (fun g=>signC g*f g) =
    dot (spechtRep (transposeTableau t)).character f := by
  apply congrArg ((Nat.card (Perm (Fin n)):ℂ)⁻¹*·)
  apply Finset.sum_congr rfl
  intro g _
  have E:=char_specht_transpose t g⁻¹
  rw [signC_inv] at E
  calc _ = f g*(signC g*(spechtRep t).character g⁻¹) := by ring
       _ = _ := by rw [E,←mul_assoc (signC g),signC_mul_self,one_mul]

private theorem signed_rank_dot {G U W : Type*} [Group G] [Fintype G] [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G U) (τ : Representation ℂ G W) (b : Bool) :
    dot τ.character (signedSquare ρ b).toRepresentation.character =
      (finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ b).toRepresentation):ℂ) :=
  rank_dot (signedSquare ρ b).toRepresentation τ

private theorem generic_difference {G U W : Type*} [Group G] [Fintype G] [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G U) (τ : Representation ℂ G W) :
    dot τ.character (fun g=>ρ.character (g^2)) =
     (finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ true).toRepresentation):ℂ)-
     (finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ false).toRepresentation):ℂ) := by
  have E : (fun g=>ρ.character (g^2)) =
      (Representation.character (V:=(signedSquare ρ true).toSubmodule) (signedSquare ρ true).toRepresentation) -
      (Representation.character (V:=(signedSquare ρ false).toSubmodule) (signedSquare ρ false).toRepresentation) := by
    funext g
    simp only [Pi.sub_apply,signedSquare_character,flipSign,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [E,map_sub,signed_rank_dot,signed_rank_dot]

private theorem twist_difference {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) :
    dot (spechtRep t).character (fun g=>(spechtRep a).character (g^2)) =
    (signedMultiplicity a t true:ℂ)-(signedMultiplicity a t false:ℂ) :=
  generic_difference (U:=Specht a) (W:=Specht t) (spechtRep a) (spechtRep t)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm (Fin n)) V} (J : SignedInvolution ρ)

private abbrev quadChar (s u : Bool) : Perm (Fin n)→ℂ :=
  Representation.character (V:=((sectorInvol J s).eig u).toSubmodule)
    ((sectorInvol J s).eig u).toRepresentation

private theorem quadrants_sum (b : Bool) (hs : ∀g,signC g*ρ.character g=ρ.character g) :
    (quadChar J true b +
    quadChar J false (!b)) =
    (fun g=>signC g*(signedSquare ρ b).toRepresentation.character g) := by
  funext g
  have E : signC g*(ρ.character g)^2=(ρ.character g)^2 := by rw [pow_two,←mul_assoc,hs]
  cases b <;> simp only [Pi.add_apply,Bool.not_true,Bool.not_false,quadChar,sector_character,
    signedSquare_character,flipSign,ite_true,Bool.false_eq_true,ite_false] <;> linear_combination -E/2

private theorem quadrants_difference (b : Bool) :
    (2:ℂ) • (quadChar J true b -
    quadChar J false (!b)) =
    (fun g=>ρ.character (g^2)) + flipSign ℂ b • (fun g=>(traceRead J g)^2) := by
  funext g
  cases b <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Bool.not_true,
    Bool.not_false,quadChar,sector_character,flipSign,ite_true,Bool.false_eq_true,ite_false] <;> ring

private theorem quad_ranks {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ (Perm (Fin n)) T) (b : Bool)
    (hs : ∀g,signC g*ρ.character g=ρ.character g) :
    ∃ x y : ℕ,
      (x:ℂ)+(y:ℂ) = dot τ.character (fun g=>signC g*(signedSquare ρ b).toRepresentation.character g) ∧
      (2:ℂ)*((x:ℂ)-(y:ℂ)) =
         dot τ.character (fun g=>ρ.character (g^2))+flipSign ℂ b*dot τ.character (fun g=>(traceRead J g)^2) := by
  let A:=((sectorInvol J true).eig (V:=((flipInvol ρ).eig true).toSubmodule) b).toRepresentation
  let D:=((sectorInvol J false).eig (V:=((flipInvol ρ).eig false).toSubmodule) (!b)).toRepresentation
  refine ⟨finrank ℂ (Representation.IntertwiningMap τ A),finrank ℂ (Representation.IntertwiningMap τ D),?_,?_⟩
  · have H:=congrArg (dot τ.character) (quadrants_sum J b hs)
    rw [map_add,quadChar,quadChar,rank_dot,rank_dot] at H
    exact H
  · have H:=congrArg (dot τ.character) (quadrants_difference J b)
    rw [map_smul,map_sub,quadChar,quadChar,rank_dot,rank_dot,map_add,map_smul] at H
    exact H

private theorem correction_le [ρ.IsIrreducible] (w:Perm (Fin n)→ℂ) (B:ℝ) (bp:0≤B)
    (small : ∀g,distinctOdd (n:=n) g.cycleType → ‖w g⁻¹‖≤B) :
    ‖dot w (fun g=>(traceRead J g)^2)‖ ≤ B := by
  have E:=split_twined_price J (fun g=>w g⁻¹) B bp small
  have pos : 0<(Nat.card (Perm (Fin n)):ℝ):=by exact_mod_cast Nat.card_pos
  change ‖(Nat.card (Perm (Fin n)):ℂ)⁻¹*∑g,(traceRead J g)^2*w g⁻¹‖≤B
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ pos]
  exact E

/-- Genuine rank bound for each of the original transposed target's two
exchange signs. The only possible character cost is the maximum on split
class types (distinct odd cycle lengths, including fixed points). -/
theorem transposed_multiplicity_bound {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (self : α.transpose=α) (t : Tableau n μ) (b : Bool) (B : ℝ) (bp:0≤B)
    (cap : ∀g,distinctOdd (n:=n) g.cycleType → ‖(spechtRep t).character g‖≤B) :
    |(signedMultiplicity a t true:ℝ)-(signedMultiplicity a t false:ℝ)| ≤
    2*(signedMultiplicity a (transposeTableau t) b:ℝ)+B := by
  let ρ:=spechtRep a
  let τ:=spechtRep t
  let _ := specht_irreducible a
  obtain ⟨J⟩:=actual_self_associator a self
  let C:=dot τ.character (fun g=>(traceRead J g)^2)
  have hs (g:Perm (Fin n)) : signC g*ρ.character g=ρ.character g := by
    calc _ = signC g*(spechtRep (transposeTableau a)).character g := by
              rw [show (spechtRep (transposeTableau a)).character g=ρ.character g from
                congrFun (specht_char_shape self (transposeTableau a) a) g]
         _ = _ := (char_specht_transpose a g).symm
  obtain ⟨x,y,S,U⟩ := quad_ranks (ρ:=ρ) J τ b hs
  rw [dot_sign_transpose] at S
  rw [signed_rank_dot (U:=Specht a) (W:=Specht (transposeTableau t)) ρ (spechtRep (transposeTableau t)) b] at S
  change (x:ℂ)+(y:ℂ)=(signedMultiplicity a (transposeTableau t) b:ℂ) at S
  rw [twist_difference] at U
  change (2:ℂ)*((x:ℂ)-(y:ℂ)) =
    (signedMultiplicity a t true:ℂ)-(signedMultiplicity a t false:ℂ)+flipSign ℂ b*C at U
  have bC : ‖C‖≤B := correction_le J τ.character B bp (fun g hg=>by
    rw [←τ.conj_char,Complex.norm_conj];exact cap g hg)
  have cc := (Complex.abs_re_le_norm C).trans bC
  have Am:= (abs_le.mp cc).1
  have Ap:= (abs_le.mp cc).2
  have Hx : 0≤(x:ℝ):=Nat.cast_nonneg x
  have Hy : 0≤(y:ℝ):=Nat.cast_nonneg y
  have R:=congrArg Complex.re U
  have V:=congrArg Complex.re S
  simp only [Complex.add_re,Complex.natCast_re] at V
  cases b <;> simp [flipSign] at R <;> apply abs_le.mpr <;> constructor <;> linarith

#print axioms transposed_multiplicity_bound
end
end KiwiLean.S0047.Assoc
