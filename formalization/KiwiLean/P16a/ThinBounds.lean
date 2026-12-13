module

public import KiwiLean.P16a.ColorsBuckets
public import KiwiLean.P16a.ExponentBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform power estimates for deterministic thinning. The only preliminary
size thresholds depend on the number of later positions and the mesh. -/

@[expose] public section
namespace KiwiLean.P16a.Thin
open Finset Filter Real Asymptotics

variable {J : ℕ} {n b δ θ η X Y F : ℝ} {e v w k : ℕ}

/-- The fixed threshold for the finite estimates. -/
structure Large (J : ℕ) (δ n : ℝ) : Prop where
  base : 2 ≤ n
  power : 16*((J:ℝ)+1) ≤ n^δ
  log : 384*((J:ℝ)+1)*Real.log n ≤ n^δ

theorem eventually_large (J : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Large J δ n := by
  let c : ℝ := 384*((J:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have hl := (isLittleO_log_rpow_atTop hδ).bound (inv_pos.mpr hc)
  have hp := (tendsto_rpow_atTop hδ).eventually_ge_atTop (16*((J:ℝ)+1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,
    tendsto_natCast_atTop_atTop.eventually hp, eventually_ge_atTop 2] with n hl hp hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨hn',hp,?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hl
  exact (le_inv_mul_iff₀ hc).mp hl

theorem Large.one (h : Large J δ n) : 1 ≤ n := by linarith only [h.base]
theorem Large.pos (h : Large J δ n) : 0 < n := by linarith only [h.base]
theorem Large.sixteen (h : Large J δ n) : 16 ≤ n^δ := by
  linarith only [h.power, Nat.cast_nonneg (α := ℝ) J]

private theorem half_floor {x : ℝ} (hx : 1 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by
  have h : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  linarith only [h,Nat.lt_floor_add_one x]

/-- The factor `n^δ` absorbs both roundings in the number and size of buckets. -/
theorem Large.pool (h : Large J δ n) (hb : 0 < b) (hδ : 0 < δ) (a : ℝ) :
    ⌊n^(a+δ)⌋₊ ≤ ⌊n^(max (a-b) 0 + 2*δ)⌋₊ * ⌊n^b⌋₊ := by
  let z := max (a-b) 0 + 2*δ
  have hz : 0 ≤ z := add_nonneg (le_max_right _ _) (by positivity)
  have hp := Real.rpow_le_rpow_of_exponent_le h.one
    (show a+δ+δ ≤ z+b by unfold z; linarith [le_max_left (a-b) 0])
  rw [Real.rpow_add h.pos (a+δ),Real.rpow_add h.pos z] at hp
  have hlo : 4*n^(a+δ) ≤ n^(a+δ)*n^δ := by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith [h.sixteen]) (rpow_pos_of_pos h.pos _).le
  have hhi := mul_le_mul (half_floor (one_le_rpow h.one hz))
    (half_floor (one_le_rpow h.one hb.le)) (rpow_pos_of_pos h.pos _).le (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply (Nat.floor_le (rpow_pos_of_pos h.pos (a+δ)).le).trans
  change _ ≤ (⌊n^z⌋₊:ℝ) * _
  linarith only [hlo,hp,hhi]

/-- Multiplication of bucket counts adds at most `2Jδ` to the tail exponent. -/
theorem Large.colors (h : Large J δ n) (a : Fin J → ℝ) (b : ℝ) :
    ((∏ j, ⌊n^(max (a j-b) 0 + 2*δ)⌋₊ : ℕ) : ℝ) ≤
      n^((∑ j, max (a j-b) 0) + 2*J*δ) := by
  rw [Nat.cast_prod]
  have he : (∑ j, max (a j-b) 0) + 2*J*δ = ∑ j, (max (a j-b) 0 + 2*δ) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [he, Real.rpow_sum_of_pos h.pos]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => Nat.floor_le (rpow_pos_of_pos h.pos _).le)

/-- Both branches in the two-color estimate dominate the number of second
endpoints, with a further factor `n^δ` to absorb constants. -/
theorem Large.color_lower (h : Large J δ n) (hδ : 0 < δ)
    (hmargin : (2*(J:ℝ)+4)*δ ≤ η) (hxy : Y ≤ X)
    (hcost : (X + Y)/2 + F ≤ θ-η)
    (he : n^(θ-δ) ≤ (e:ℝ)) (hv : (v:ℝ) ≤ n^(X+δ))
    (hk : (k:ℝ) ≤ n^(F+2*J*δ)) (hv₀ : 0 < v) (hk₀ : 0 < k) :
    n^(Y+2*δ) ≤ colorBound e v k := by
  have hn := h.pos
  have h16 := h.sixteen
  unfold colorBound
  refine le_min ((le_div_iff₀ (by positivity)).mpr ?_) ((le_div_iff₀ (by positivity)).mpr ?_)
  · calc
      _ ≤ n^(Y+2*δ) * (n^δ * n^(F+2*J*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hk (by positivity)
          (by positivity)) (by positivity)
      _ ≤ n^(θ-δ) := by
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le h.one (by linarith only [hxy,hcost,hmargin])
      _ ≤ _ := he
  · calc
      _ ≤ n^(Y+2*δ) * (n^δ * n^(X+δ) * (n^(F+2*J*δ))^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul h16 hv (by positivity) (by positivity))
            (pow_le_pow_left₀ (by positivity) hk 2) (by positivity) (by positivity)) (by positivity)
      _ ≤ (n^(θ-δ))^2 := by
        rw [sq,sq,← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_add hn,
          ← Real.rpow_add hn,← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le h.one (by linarith only [hδ,hmargin,hcost])
      _ ≤ _ := pow_le_pow_left₀ (by positivity) he 2

/-- The selected subfamily costs at most the desired power, uniformly
over the possible values of the endpoint exponents. -/
theorem Large.cost (h : Large J δ n) (b : ℝ) (hw₀ : 0 < w) (hw : (w:ℝ) ≤ n) :
    96 * ((⌊n^b⌋₊ + (Icc 1 ⌊n^b⌋₊).card + 2*(Fintype.card (Fin J) * ⌊n^b⌋₊) : ℕ):ℝ) *
      Real.log (2*w) ≤ n^(b+δ) := by
  have hn := h.pos
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw₀
  have hl : Real.log (2*w) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity),two_mul]
    exact add_le_add (log_le_log (by norm_num) h.base) (log_le_log (by positivity) hw)
  rw [Nat.card_Icc,Nat.add_sub_cancel,Fintype.card_fin,Real.rpow_add hn]
  push_cast
  calc
    _ ≤ 96 * ((⌊n^b⌋₊:ℝ) + ⌊n^b⌋₊ + 2*(J*(⌊n^b⌋₊:ℝ))) * (2*Real.log n) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (⌊n^b⌋₊:ℝ) * (384*((J:ℝ)+1)*Real.log n) := by ring
    _ ≤ _ := mul_le_mul (Nat.floor_le (rpow_pos_of_pos hn _).le) h.log
      (mul_nonneg (by positivity) (log_nonneg h.one)) (by positivity)

end KiwiLean.P16a.Thin
