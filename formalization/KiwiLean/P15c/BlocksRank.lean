module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rank averaging step of §1. We work directly with the relation spaces
of the block families. Restriction to the fixed last coordinate, followed by
summation over the choices, embeds their product into a space of dimension L. -/

@[expose] public section
namespace KiwiLean.P15c
open Finset Module

variable (F : Type) [Field F] {E : Type} [AddCommGroup E] [Module F E] {s K L : ℕ}

private theorem sum_relations
    (c : Fin K → Fin (s + 1) × Fin L → E) (w : Fin L → E)
    (hfix : ∀ i l, c i (Fin.last s, l) = w l)
    (hw : LinearIndependent F w)
    (hc : LinearIndependent F (fun p : Fin K × Fin s × Fin L ↦
      c p.1 (p.2.1.castSucc, p.2.2))) :
    (∑ i, finrank F (LinearMap.ker (Fintype.linearCombination F (c i)))) ≤ L := by
  let R (i : Fin K) := LinearMap.ker (Fintype.linearCombination F (c i))
  let T : ((i : Fin K) → R i) →ₗ[F] (Fin L → F) :=
    { toFun := fun x l ↦ ∑ i, (x i).val (Fin.last s, l)
      map_add' := by intros; ext; simp [sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum] }
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have rel (i : Fin K) :
        (∑ j : Fin s, ∑ l : Fin L, (x i).val (j.castSucc, l) • c i (j.castSucc, l)) +
          (∑ l : Fin L, (x i).val (Fin.last s, l) • w l) = 0 := by
      have h := LinearMap.mem_ker.mp (x i).property
      rw [Fintype.linearCombination_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc] at h
      simpa only [hfix] using h
    have hz : (∑ i, ∑ l : Fin L, (x i).val (Fin.last s, l) • w l) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun l _ ↦ ?_
      have hl : ∑ i, (x i).val (Fin.last s, l) = 0 := congrFun hx l
      rw [← sum_smul, hl, zero_smul]
    have hsum : (∑ p : Fin K × Fin s × Fin L,
        (x p.1).val (p.2.1.castSucc, p.2.2) • c p.1 (p.2.1.castSucc, p.2.2)) = 0 := by
      have h := sum_eq_zero (s := univ) (fun i _ ↦ rel i)
      rw [sum_add_distrib, hz, add_zero] at h
      simpa only [Fintype.sum_prod_type] using h
    have hx₀ (i : Fin K) (j : Fin s) (l : Fin L) :
        (x i).val (j.castSucc, l) = 0 :=
      Fintype.linearIndependent_iff.mp hc
        (fun p ↦ (x p.1).val (p.2.1.castSucc, p.2.2)) hsum (i, j, l)
    funext i
    apply Subtype.ext
    funext ⟨j, l⟩
    change (x i).val (j, l) = 0
    refine Fin.lastCases ?_ (fun j ↦ hx₀ i j l) j
    have hr := rel i
    simp only [hx₀, zero_smul, sum_const_zero, zero_add] at hr
    exact Fintype.linearIndependent_iff.mp hw (fun l ↦ (x i).val (Fin.last s, l)) hr l
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin] at h
  exact h

/-- Some choice of the moving blocks has at most `L / K` independent relations. -/
theorem small_relation_space (hK : 0 < K)
    (c : Fin K → Fin (s + 1) × Fin L → E) (w : Fin L → E)
    (hfix : ∀ i l, c i (Fin.last s, l) = w l)
    (hw : LinearIndependent F w)
    (hc : LinearIndependent F (fun p : Fin K × Fin s × Fin L ↦
      c p.1 (p.2.1.castSucc, p.2.2))) :
    ∃ i, K * finrank F (LinearMap.ker (Fintype.linearCombination F (c i))) ≤ L := by
  have hs := sum_relations F c w hfix hw hc
  by_contra! h
  have hn : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, mem_univ _⟩
  have hlt := sum_lt_sum_of_nonempty hn (fun i _ ↦ h i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left K hs)

/-- Rank-nullity converts the bound on relations to the claimed rank estimate. -/
theorem block_rank (c : Fin s × Fin L → E)
    (h : K * finrank F (LinearMap.ker (Fintype.linearCombination F c)) ≤ L) :
    K * (s * L) ≤ K * finrank F (Submodule.span F (Set.range c)) + L := by
  have hdim := (Fintype.linearCombination F c).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hdim
  rw [← hdim, Nat.mul_add]
  exact Nat.add_le_add_left h _

end KiwiLean.P15c
