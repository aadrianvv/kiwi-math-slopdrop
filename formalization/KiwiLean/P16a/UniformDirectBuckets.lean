module

public import KiwiLean.P16a.UniformDirectScale

/-! The quotient of `z-1` by the bucket length is a color index. In the
smallest bucket it costs nothing, while every other bucket can be charged
against the tail bound at the slightly smaller cutoff `b - 3δ`. -/

@[expose] public section
namespace KiwiLean.P16a.Uniform
open Finset Real Profile

variable {ι : Type} {n J : ℕ} {δ θ b X Y : ℝ}

def bucket (L z : ℕ) := (z-1)/L

def pool (L : ℕ) (c : Fin J → ℕ) :=
  univ.biUnion fun j => Ioc (c j * L) (c j * L + L)

lemma pool_card (L : ℕ) (c : Fin J → ℕ) :
    (pool L c).card ≤ Fintype.card (Fin J) * L := by
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ L fun _ _ => by simp [Nat.card_Ioc]

lemma pool_cover {L : ℕ} (hL : 0 < L) (p : Fin J → ℕ) (hp : ∀ j, 1 ≤ p j) :
    univ.image p ⊆ pool L (fun j => bucket L (p j)) := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  refine mem_biUnion.mpr ⟨j,hj,mem_Ioc.mpr ?_⟩
  have := hp j
  dsimp only [bucket]
  have := Nat.div_mul_le_self (p j-1) L
  have := Nat.lt_div_mul_add (a := p j-1) hL
  omega

lemma bucket_fee (h : Scale n δ) (hb : 0 < b) {z : ℕ} (hz : 1 ≤ z) :
    fee (log n) (bucket ⌊(n:ℝ)^b⌋₊ z) ≤
      (n:ℝ)^(max (weight n z - (b - 3*δ)) 0) := by
  let L := ⌊(n:ℝ)^b⌋₊
  let q := bucket L z
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Nat.floor_pos.mpr (one_le_rpow h.one hb.le)
  have hh : (n:ℝ)^b ≤ 2*L := by
    have hu : (n:ℝ)^b < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hq : (q:ℝ) * L ≤ z := by
    exact_mod_cast (Nat.div_mul_le_self (z-1) L).trans (Nat.sub_le _ _)
  have hz' : (z:ℝ) ≤ (n:ℝ)^(weight n z) := (weight_le_iff h.base hz).mp le_rfl
  change fee _ q ≤ _
  by_cases he : q = 0
  · rw [fee, ite_eq_left he]
    exact one_le_rpow h.one (le_max_right _ _)
  rw [fee, ite_eq_right he, ← h.power_two]
  apply le_trans _ (rpow_le_rpow_of_exponent_le h.one (le_max_left _ _))
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos h.pos b)).mp
  rw [← rpow_add h.pos, show weight n z - (b - 3*δ) + b = 2*δ + (δ + weight n z) by ring,
    rpow_add h.pos, rpow_add h.pos δ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos h.pos _).le
  calc
    _ ≤ q * (2*(L:ℝ)) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = 2 * ((q:ℝ) * L) := by ring
    _ ≤ _ := mul_le_mul (by rw [h.power]; linarith only [h.big]) (hq.trans hz')
      (by positivity) (rpow_pos_of_pos h.pos _).le

lemma bucket_product (h : Scale n δ) (hb : 0 < b)
    {P : Finset ℕ} {x y : ℕ} {p : Fin J → ℕ}
    (ht : Pieces n b (θ-10*δ) P x y p)
    (hx : X ≤ max (weight n x) b) (hy : Y ≤ max (weight n y) b)
    (hX : X ≤ θ-10*δ) (hY : Y ≤ θ-10*δ)
    (hc : thinningCost univ (fun j => weight n (p j)) (weight n x) (weight n y)
      (b-3*δ) ≤ θ-10*δ) :
    ∏ j, fee (log n) (bucket ⌊(n:ℝ)^b⌋₊ (p j)) ≤ (n:ℝ)^(θ-10*δ-(X+Y)/2) := by
  by_cases hby : b ≤ weight n y
  · rw [max_eq_left (hby.trans ht.y_le)] at hx
    rw [max_eq_left hby] at hy
    refine le_trans (prod_le_prod₀ (fun _ _ => (fee_pos (zero_lt_one.trans_le h.log_one) _).le)
      (fun j _ => bucket_fee h hb (ht.p_pos j))) ?_
    rw [← Real.rpow_sum_of_pos h.pos]
    apply rpow_le_rpow_of_exponent_le h.one
    unfold thinningCost at hc
    linarith only [hc,hx,hy,le_max_left (weight n x) (b-3*δ),le_max_left (weight n y) (b-3*δ)]
  have he (j : Fin J) : bucket ⌊(n:ℝ)^b⌋₊ (p j) = 0 := by
    have hz := Nat.le_floor ((weight_le_iff h.base (ht.p_pos j)).mp
      ((ht.p_le j).trans (le_of_not_ge hby)))
    have := ht.p_pos j
    exact Nat.div_eq_of_lt (by omega)
  simp only [he, fee, ite_true, prod_const_one]
  exact one_le_rpow h.one (by linarith)

end KiwiLean.P16a.Uniform
