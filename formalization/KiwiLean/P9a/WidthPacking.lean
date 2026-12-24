import KiwiLean.P9a.WidthTransport

/-! A short dual normal follows by packing d-dimensional grid centers.
The factor four gives strict coordinate separation even for a closed cover. -/
namespace KiwiLean.P9a.Geometry
open Set Module Wave2_6
noncomputable section

variable {d u : ℕ}

private theorem normalized_cell {a x t : ℝ} (ht : 0 < t)
    (h : |(a + 1/2) / t - x| ≤ 1 / (4*t)) :
    a < t*x ∧ t*x < a+1 := by
  obtain ⟨hl, hh⟩ := abs_le.mp h
  field_simp at hl hh
  constructor <;> linarith

private theorem cells_separate {a b : Fin u} {x : ℝ}
    (ha : (a.val : ℝ) < x ∧ x < a.val+1)
    (hb : (b.val : ℝ) < x ∧ x < b.val+1) : a = b := by
  have h₁ : a.val < b.val + 1 := by exact_mod_cast ha.1.trans hb.2
  have h₂ : b.val < a.val + 1 := by exact_mod_cast hb.1.trans ha.2
  exact Fin.ext (by omega)

private theorem cell_cube (hd : (0 : ℝ) < d) {x : ℝ} (a : Fin u)
    (h : (a.val : ℝ) < d*(u : ℝ)*x ∧ d*(u : ℝ)*x < a.val+1) :
    x ∈ Icc 0 (1 / (d : ℝ)) := by
  have hu : (0 : ℝ) < u := Nat.cast_pos.mpr ((Nat.zero_le a.val).trans_lt a.isLt)
  have he : (a.val : ℝ) + 1 ≤ u := by exact_mod_cast a.isLt
  constructor
  · exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg a.val).trans h.1.le) (by positivity)
  rw [le_div_iff₀ hd]
  apply (mul_le_mul_iff_left₀ hu).mp
  linarith [h.2]

theorem packed_dual (hd : 0 < d) (hu : 0 < u) (P : Poly d) (hL : P.pts.card < u ^ d)
    (o : ZVec d) (g : RVec d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hbox : ∀ z : ZVec d, (∀ i, g (standardLattice z) i ∈ Icc 0 (1/(d : ℝ))) → z+o ∈ P.pts) :
    ShortDual (transported g) (4 * (d : ℝ)^3 * u) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  let t := (d : ℝ)*u
  have ht : 0 < t := by unfold t; positivity
  by_contra hn
  have pick (a : Fin d → Fin u) :
      ∃ z : ZVec d, ∀ i, ((a i).val : ℝ) < t * g (standardLattice z) i ∧
        t * g (standardLattice z) i < (a i).val + 1 := by
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (((a i).val : ℝ) + 1/2) / t
    obtain ⟨w, hw, hdist⟩ := cover_of_no_short_dual (transported g) (by positivity) hn x
    obtain ⟨z, rfl⟩ := (mem_transported g w).mp hw
    refine ⟨z, ?_⟩
    intro i
    apply normalized_cell ht
    have hh := (PiLp.norm_apply_le (x - g (standardLattice z)) i).trans hdist
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin,
      show (d : ℝ)^2 / (4 * (d : ℝ)^3 * u) = 1/(4*t) by unfold t; field_simp] at hh
    exact hh
  choose z hz using pick
  have hmem (a) : z a + o ∈ P.pts := hbox _ (fun i ↦ cell_cube hd' (a i) (hz a i))
  let p : (Fin d → Fin u) → ↥P.pts := fun a ↦ ⟨z a + o, hmem a⟩
  have hinj : Function.Injective p := by
    intro a b he
    have he' : z a = z b := add_right_cancel (congrArg Subtype.val he)
    funext i
    exact cells_separate (hz a i) (by rw [he']; exact hz b i)
  apply hL.not_ge
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective p hinj

#print axioms packed_dual
end
end KiwiLean.P9a.Geometry
