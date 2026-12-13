module

public import KiwiLean.P6a.StableGridBasic
public import Mathlib.Analysis.Convex.Combination

/-! The nonnegative part of the marginal description is precisely the
convex hull of independent-set indicators. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ}

/-- The stable-set polytope, defined directly as a convex hull. -/
def stablePolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {x | ∃ S : Finset V, Gᶜ.IsClique (S : Set V) ∧
    x = fun i => if i ∈ S then 1 else 0}

/-- Every point of the box under one stable indicator belongs to the hull:
each corner is the indicator of a subset of the original set. -/
private lemma box_mem_stablePolytope {S : Finset V} (hs : Gᶜ.IsClique (S : Set V))
    (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    (fun i => if i ∈ S then p i else 0) ∈ stablePolytope G := by
  let t (i : V) : Set ℝ := {0, if i ∈ S then 1 else 0}
  refine convexHull_mono (s := Set.univ.pi t) ?_ (mem_convexHull_pi ?_)
  · intro y hy
    have h (i : V) : y i = 0 ∨ y i = if i ∈ S then 1 else 0 := hy i (Set.mem_univ _)
    refine ⟨S.filter (fun i => y i ≠ 0), ?_, ?_⟩
    · exact fun _ hi _ hj hij => hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    · funext i
      by_cases hi : y i = 0
      · simp [hi]
      · simpa only [mem_filter, ne_eq, hi, not_false_eq_true, and_true] using (h i).resolve_left hi
  · intro i _
    change (if i ∈ S then p i else 0) ∈ convexHull ℝ {0, if i ∈ S then (1:ℝ) else 0}
    rw [convexHull_pair, segment_eq_Icc (by split <;> simp)]
    split
    · exact ⟨hp i,hp' i⟩
    · exact ⟨le_rfl, le_rfl⟩

private lemma stablePolytope_subset (G : SimpleGraph V) :
    stablePolytope G ⊆ {x | (∀ i, 0 ≤ x i) ∧ StableHull G 1 x} := by
  apply convexHull_min
  · rintro _ ⟨S,hS,rfl⟩
    refine ⟨fun i => ite_nonneg zero_le_one le_rfl, ?_⟩
    exact StableHull.of_family {S} id (fun _ => 1) (by simp) (by simp) (by simpa using hS) (by simp only [sum_singleton, id, le_refl, implies_true])
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
    have h := (hx'.smul ha).add (hy'.smul hb)
    rw [mul_one,mul_one,hab] at h
    exact h

/-- Trim every coordinate of every indicator by the same coordinate-specific
factor so that its marginal equals the target. -/
theorem mem_stablePolytope : x ∈ stablePolytope G ↔ (∀ i, 0 ≤ x i) ∧ StableHull G 1 x := by
  refine ⟨fun h => stablePolytope_subset G h, ?_⟩
  rintro ⟨hx, w, hw, ht, hc, hm⟩
  let y (i : V) := ∑ S, if i ∈ S then w S else 0
  let p (i : V) := x i / y i
  have hn (i : V) : 0 ≤ y i := (hx i).trans (hm i)
  have hp (i : V) : 0 ≤ p i := div_nonneg (hx i) (hn i)
  have hp' (i : V) : p i ≤ 1 := by
    rcases (hn i).eq_or_lt with h | h
    · simp [p, ← h]
    exact (div_le_one h).mpr (hm i)
  let z (S : Finset V) (i : V) := if i ∈ S then p i else 0
  let T := univ.filter (fun S => 0 < w S)
  have he (f : Finset V → ℝ) : ∑ S ∈ T, w S * f S = ∑ S, w S * f S := by
    refine sum_subset (filter_subset _ _) fun S _ hS => ?_
    have : w S = 0 := (hw S).eq_or_lt.resolve_right (fun hs =>
      hS (mem_filter.mpr ⟨mem_univ _,hs⟩)) |>.symm
    rw [this, zero_mul]
  have he' : ∑ S ∈ T, w S = 1 := by simpa [ht] using he (fun _ => 1)
  have heq : ∑ S ∈ T, w S • z S = x := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [he (fun S => z S i)]
    calc
      _ = y i * p i := by
        unfold y z
        rw [sum_mul]
        exact sum_congr rfl fun S _ => by split <;> simp
      _ = x i := by
        rcases (hn i).eq_or_lt with h | h
        · have hxz := le_antisymm ((hm i).trans h.ge) (hx i)
          rw [← h, zero_mul, hxz]
        exact mul_div_cancel₀ _ h.ne'
  rw [← heq]
  exact (convex_convexHull ℝ _).sum_mem (fun S _ => hw S) he'
    (fun S hS => box_mem_stablePolytope (hc S (mem_filter.mp hS).2) p hp hp')

/-- For a positive mesh denominator, divide a grid point by the denominator
to obtain exactly the corresponding point of the stable-set polytope. -/
theorem mem_stableGrid_iff_div {k : ℕ} (hk : 0 < k) {z : V → ℕ} :
    z ∈ stableGrid G k ↔ (fun i => (z i : ℝ) / k) ∈ stablePolytope G := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mem_stablePolytope, mem_stableGrid]
  constructor
  · intro h
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hk'.le, ?_⟩
    simpa only [inv_mul_cancel₀ hk'.ne', ← div_eq_inv_mul] using h.smul (inv_nonneg.mpr hk'.le)
  · rintro ⟨_,h⟩
    simpa only [mul_one, mul_div_cancel₀ _ hk'.ne'] using h.smul hk'.le

end
end KiwiLean.P6a
