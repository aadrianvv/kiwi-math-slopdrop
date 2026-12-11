import KiwiLean.WeightEnumerator.Wave41_8Parity
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace KiwiLean.Wave41_8
open scoped BigOperators

variable {α : Type*} [Fintype α]

abbrev Block (α : Type*) [Fintype α] :=
  Fin (2^(Fintype.card α)-1) ⊕ {m : Mask α // m≠0}

def clauseEval (f u : Mask α) (h y : Bit) : Block α → Bit
  | .inl _ => y
  | .inr m => y + dot u m.val + h*(1+dot f m.val)

noncomputable def weight {ι : Type*} [Finite ι] (g : ι → Bit) : ℕ := Nat.card {i // g i=1}

theorem bit_add_one (a : Bit) : a+1=1 ↔ a=0 := by decide +revert
theorem one_add_bit (a : Bit) : 1+a=1 ↔ a=0 := by decide +revert
theorem add_one_add (a b : Bit) : a+(1+b)=1+(a+b) := by abel

theorem clause_one_zero (f u : Mask α) (m : {m : Mask α // m≠0}) :
    clauseEval f u 1 0 (.inr m) = 1 ↔ dot (u+f) m.val = 0 := by
  simp only [clauseEval,zero_add,one_mul,add_one_add,dot_add,one_add_bit]

theorem clause_one_flip (f u : Mask α) (c : Block α) :
    clauseEval f u 1 1 c=1 ↔ clauseEval f u 1 0 c=0 := by
  cases c with
  | inl i => simp [clauseEval]
  | inr i =>
    have H : clauseEval f u 1 1 (.inr i) = clauseEval f u 1 0 (.inr i)+1 := by
      simp only [clauseEval]
      abel
    rw [H,bit_add_one]

theorem block_card :
    Nat.card (Block α)=2*(2^(Fintype.card α)-1) := by
  classical
  have E := Nat.card_congr (Equiv.sumCompl (fun m : Mask α => m=0))
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Mask α),Fintype.card_fun,ZMod.card] at E
  have HE : Nat.card {m : Mask α // m=0}=1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext (a.prop.trans b.prop.symm)⟩,⟨⟨0,rfl⟩⟩⟩
  rw [HE] at E
  rw [Nat.card_sum,Nat.card_fin]
  change 1 + Nat.card {m : Mask α // m≠0} = 2^(Fintype.card α) at E
  omega

theorem clause_weights_sum (f u : Mask α) :
    weight (clauseEval f u 1 0)+weight (clauseEval f u 1 1)=2*(2^(Fintype.card α)-1) := by
  classical
  have E := Nat.card_congr (Equiv.sumCompl (fun m : Block α => clauseEval f u 1 0 m=1))
  rw [Nat.card_sum,block_card] at E
  have H : Nat.card {m : Block α // ¬clauseEval f u 1 0 m=1} =
      Nat.card {m : Block α // clauseEval f u 1 1 m=1} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro m
    rw [clause_one_flip]
    constructor
    · exact (bit_zero_or_one _).resolve_right
    · intro h
      rw [h]
      decide
  rw [H] at E
  exact E

theorem clause_y0_count (f u : Mask α) :
    weight (clauseEval f u 1 0)+1=Nat.card {m : Mask α // dot (u+f) m=0} := by
  classical
  let T := {m : Mask α // dot (u+f) m=0}
  let U := {m : Mask α // m≠0 ∧ dot (u+f) m=0}
  let g : U → {c : Block α // clauseEval f u 1 0 c=1} :=
    fun m => ⟨.inr ⟨m.val,m.prop.1⟩,(clause_one_zero f u _).mpr m.prop.2⟩
  have hBij : Function.Bijective g := by
    constructor
    · intro e d h
      apply Subtype.ext
      have E := congrArg Subtype.val h
      change Sum.inr (α:=Fin (2^(Fintype.card α)-1)) (⟨e.val,e.prop.1⟩ : {m : Mask α // m≠0}) =
        Sum.inr (⟨d.val,d.prop.1⟩ : {m : Mask α // m≠0}) at E
      have J := Sum.inr.inj E
      exact congrArg (fun m : {m : Mask α // m≠0} => m.val) J
    · rintro ⟨c,hc⟩
      cases c with
      | inl i => change (0:Bit)=1 at hc; exact (by decide : (0:Bit)≠1) hc |>.elim
      | inr m =>
        refine ⟨⟨m.val,m.prop,(clause_one_zero f u m).mp hc⟩,Subtype.ext rfl⟩
  have H : Nat.card U = weight (clauseEval f u 1 0) := Nat.card_congr (Equiv.ofBijective g hBij)
  have HE := Nat.card_congr (Equiv.sumCompl (fun m : T => m.val=0))
  rw [Nat.card_sum] at HE
  have H₀ : Nat.card {m : T // m.val=0}=1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext (Subtype.ext (a.prop.trans b.prop.symm))⟩,
      ⟨⟨⟨0,dot_zero_right (u+f)⟩,rfl⟩⟩⟩
  have H₁ : Nat.card {m : T // ¬m.val=0}=Nat.card U := by
    apply Nat.card_congr
    exact ⟨fun m => ⟨m.val.val,m.prop,m.val.prop⟩,fun m => ⟨⟨m.val,m.prop.2⟩,m.prop.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [H₀,H₁,H] at HE
  exact (Nat.add_comm ..).trans HE

variable [Nonempty α]

theorem block_weight_exact (f u : Mask α) :
    if u=f then
      weight (clauseEval f u 1 0)=2^(Fintype.card α)-1 ∧
        weight (clauseEval f u 1 1)=2^(Fintype.card α)-1
    else
      weight (clauseEval f u 1 0)=2^(Fintype.card α-1)-1 ∧
        weight (clauseEval f u 1 1)=3*2^(Fintype.card α-1)-1 := by
  classical
  have H := clause_weights_sum f u
  have H₀ := clause_y0_count f u
  by_cases h : u=f
  · rw [ite_eq_left h]
    have HE : u+f=0 := by
      subst u
      funext i
      exact (by decide +revert : ∀ a : Bit, a+a=0) (f i)
    rw [HE] at H₀
    have H₁ : Nat.card {m : Mask α // dot 0 m=0}=2^(Fintype.card α) := by
      have E : {m : Mask α // dot 0 m=0} ≃ Mask α :=
        ⟨Subtype.val,fun m => ⟨m,by simp [dot]⟩,fun _ => rfl,fun _ => rfl⟩
      rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
    rw [H₁] at H₀
    omega
  · rw [ite_eq_right h]
    have HN : u+f≠0 := by
      intro he
      apply h
      funext i
      have H := congrFun he i
      exact (by decide +revert : ∀ a b : Bit, a+b=0 → a=b) (u i) (f i) H
    rw [dot_count_zero (u+f) HN] at H₀
    have HP : 2^(Fintype.card α) = 2*2^(Fintype.card α-1) := by
      have h := Nat.succ_pred_eq_of_pos (Fintype.card_pos (α:=α))
      conv_lhs => rw [←h]
      rw [pow_succ,Nat.mul_comm]
      rfl
    have hpos : 0<2^(Fintype.card α-1) := by positivity
    have Htot : 2*(2^(Fintype.card α)-1)=2*(2*2^(Fintype.card α-1)-1) := by omega
    omega

#print axioms block_weight_exact
end KiwiLean.Wave41_8
