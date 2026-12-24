module

public import KiwiLean.P6a.BoxBasic
public import KiwiLean.P6a.ContainersJoint

/-! Discretization of the clique constraints. A forbidden hyperedge consists
of a clique with one grid label per vertex, of total weight greater than one. -/

@[expose] public section
namespace KiwiLean.P6a.Grid
open Finset Containers
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {R : ℕ}

def weight (d : V → Fin (R+1)) (i : V) : ℝ := (d i).val / (R:ℝ)

def liftSet (d : V → Fin (R+1)) (S : Finset V) : Finset (V × Fin (R+1)) :=
  S.image fun i => (i,d i)

def forbidden (G : SimpleGraph V) (R r : ℕ) : Finset (Finset (V × Fin (R+1))) := by
  classical
  exact univ.filter fun e => ∃ (d : V → Fin (R+1)) (S : Finset V),
    S ∈ badCliques G (weight d) r ∧ e = liftSet d S

variable {G : SimpleGraph V} {d : V → Fin (R+1)} {r : ℕ}

omit [Fintype V] in
theorem lift_card (d : V → Fin (R+1)) (S : Finset V) : (liftSet d S).card = S.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

omit [Fintype V] in
theorem lift_inj (d : V → Fin (R+1)) : Function.Injective (liftSet d) := by
  have h (S : Finset V) : (liftSet d S).image Prod.fst = S := by
    simp [liftSet, image_image, Function.comp_def]
  exact Function.LeftInverse.injective (g := fun e : Finset (V × Fin (R+1)) => e.image Prod.fst) h

theorem uniform (G : SimpleGraph V) (R r : ℕ) : ∀ e ∈ forbidden G R r, e.card = r := by
  intro e he
  obtain ⟨_,d,S,hS,rfl⟩ := mem_filter.mp he
  exact (lift_card d S).trans (mem_badCliques.mp hS).1

/-- Rounding down preserves every clique inequality. -/
theorem round_down (hR : 0 < R) (x : V → ℝ) (hx : Feasible G x) (h₀ : ∀ i, 0 ≤ x i) :
    ∃ d : V → Fin (R+1), (∀ i, x i ≤ weight d i + 1/(R:ℝ)) ∧
      ∀ r, Independent (forbidden G R r) (liftSet d univ) := by
  classical
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h₁ (i : V) : x i ≤ 1 := by
    simpa using hx {i} (by simp)
  have he (i : V) : ⌊x i * R⌋₊ < R+1 := by
    apply Nat.lt_succ_of_le
    exact (Nat.floor_mono (mul_le_of_le_one_left hR'.le (h₁ i))).trans_eq (Nat.floor_natCast R)
  let d (i : V) : Fin (R+1) := ⟨⌊x i * R⌋₊,he i⟩
  have hdx (i : V) : weight d i ≤ x i :=
    (div_le_iff₀ hR').mpr (Nat.floor_le (mul_nonneg (h₀ i) hR'.le))
  refine ⟨d,fun i => ?_,?_⟩
  · rw [weight,← add_div, le_div_iff₀ hR']
    exact (Nat.lt_floor_add_one _).le
  intro r e hmem hsub
  obtain ⟨_,d',S,hS,rfl⟩ := mem_filter.mp hmem
  obtain ⟨_,hcl,hgt⟩ := mem_badCliques.mp hS
  refine hgt.not_ge (le_trans (sum_le_sum ?_) (hx S hcl))
  intro i hi
  have hpair : (i,d' i) ∈ liftSet d univ := hsub (mem_image_of_mem _ hi)
  obtain ⟨j,_,hj⟩ := mem_image.mp hpair
  obtain ⟨rfl,hj'⟩ := Prod.mk.inj hj
  simpa only [weight,hj'] using hdx j

/-- Every violating clique of a vector present in a container determines
a different forbidden hyperedge in that container. -/
theorem bad_le (G : SimpleGraph V) (r : ℕ) {B : Finset (V × Fin (R+1))}
    (hd : ∀ i, (i,d i) ∈ B) :
    (badCliques G (weight d) r).card ≤ (induced (forbidden G R r) B).card := by
  classical
  rw [← card_image_of_injective _ (lift_inj d)]
  apply card_le_card
  intro e he
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d,S,hS,rfl⟩,?_⟩
  exact image_subset_iff.mpr fun i _ => hd i

end
end KiwiLean.P6a.Grid
