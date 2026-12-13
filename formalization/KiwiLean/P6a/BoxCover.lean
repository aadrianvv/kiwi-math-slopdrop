module

public import KiwiLean.P6a.BoxGrid

/-! A polynomial box cover for the nonnegative clique polytope. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Containers Grid
noncomputable section

namespace Grid

variable {V : Type} [DecidableEq V] {R : ℕ}

/-- The largest mesh label present at each first coordinate. We use only
containers in which every first coordinate occurs. -/
def topLabel (B : Finset (V × Fin (R+1))) (i : V) : Fin (R+1) :=
  (univ.filter fun j => (i,j) ∈ B).sup id

theorem topLabel_mem {B : Finset (V × Fin (R+1))} (h : ∀ i, ∃ j, (i,j) ∈ B) (i : V) :
    (i,topLabel B i) ∈ B := by
  obtain ⟨j,hj⟩ := h i
  have hn : (univ.filter fun k => (i,k) ∈ B).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hmem : topLabel B i ∈ (univ.filter fun k => (i,k) ∈ B) := by
    simpa [topLabel] using sup_mem_of_nonempty (f := id) hn
  exact (mem_filter.mp hmem).2

theorem weight_le_top {B : Finset (V × Fin (R+1))} {d : V → Fin (R+1)}
    {i : V} (h : (i,d i) ∈ B) : weight d i ≤ weight (topLabel B) i := by
  have hle : d i ≤ topLabel B i := le_sup (f := id) (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

theorem polynomial (n u k : ℕ) : (n*u+1)^k ≤ (n+1)^(u*k) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_comm n]
  exact_mod_cast one_add_mul_le_pow (show (-2:ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n]) u

theorem scale {r m : ℕ} (hr : r ≤ m) {ζ : ℝ} (hζ : 0 < ζ) (n R : ℕ) :
    (ζ / ((R:ℝ)+1)^m) * ((↑(n*(R+1)) : ℝ)^r) ≤ ζ * (n:ℝ)^r := by
  push_cast
  rw [mul_pow,mul_comm ((n:ℝ)^r),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hr) hζ.le

end Grid

/-- Uniform in the graph and its size, the exponent depends only on the mesh,
the largest clique size tested, and the tolerance for violating cliques. -/
theorem box_cover {m R : ℕ} {ζ : ℝ} (hR : 0 < R) (hζ : 0 < ζ) :
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      ∃ A : Finset (V → ℝ), A.card ≤ (Fintype.card V+1)^K ∧
        (∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ a ∈ A, ∀ i, x i ≤ a i+1/(R:ℝ)) ∧
        ∀ a ∈ A, (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
          ∀ r ∈ Icc 1 m, ((badCliques G a r).card : ℝ) ≤ ζ * (Fintype.card V:ℝ)^r := by
  classical
  let ε := ζ / ((R:ℝ)+1)^m
  have hε : 0 < ε := by unfold ε; positivity
  let ranks := Icc 1 m
  let k := ∑ r ∈ ranks, containerExponent (r-1) ε
  refine ⟨(R+1)*k,?_⟩
  intro V _ _ _ G
  obtain ⟨C,hcard,hbad,hcover⟩ := simultaneous_containers ranks
    (fun _ hr => (mem_Icc.mp hr).1) hε (forbidden G R) (fun r _ => uniform G R r)
  let C' := C.filter fun B => ∀ i, ∃ j, (i,j) ∈ B
  let f (B : Finset (V × Fin (R+1))) := weight (topLabel B)
  refine ⟨C'.image f,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin] at hcard
    exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans
      (hcard.trans (polynomial _ _ k)))
  · intro x hx h₀
    obtain ⟨d,hround,hind⟩ := round_down hR x hx h₀
    obtain ⟨B,hB,hinc⟩ := hcover _ (fun r _ => hind r)
    have hd (i : V) : (i,d i) ∈ B := hinc (mem_image_of_mem _ (mem_univ i))
    have hb : B ∈ C' := mem_filter.mpr ⟨hB,fun i => ⟨d i,hd i⟩⟩
    exact ⟨f B,mem_image_of_mem _ hb,fun i => (hround i).trans
      (add_le_add (weight_le_top (hd i)) le_rfl)⟩
  · intro a ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    obtain ⟨hB,hfull⟩ := mem_filter.mp hB
    constructor
    · intro i
      unfold f weight
      exact ⟨by positivity, (div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (topLabel B i).isLt))⟩
    intro r hr
    have hu := hbad B hB r hr
    rw [Fintype.card_prod,Fintype.card_fin] at hu
    exact (Nat.cast_le.mpr (bad_le G r (topLabel_mem hfull))).trans
      (hu.trans (scale (mem_Icc.mp hr).2 hζ _ R))

end
end KiwiLean.P6a
