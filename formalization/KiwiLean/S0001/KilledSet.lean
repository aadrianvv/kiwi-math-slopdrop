import KiwiLean.S0001.Poisson
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace KiwiLean.S0001.KilledSet
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
open Poisson

/-- Killed generator, with a boundary row at the target. -/
def killed (a : V → V → ℝ) (B : Finset V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun h x := if x ∈ B then h x else ∑ z, a x z * (h x - h z)
  map_add' h g := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · simp only [hx, ite_false, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _; ring
  map_smul' c h := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · simp only [hx, ite_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _; ring

lemma killed_apply (a : V → V → ℝ) (B : Finset V) (h : V → ℝ) (x : V) :
    killed a B h x = if x ∈ B then h x else ∑ z, a x z * (h x - h z) := rfl

/-- Discrete maximum principle; no stochastic process construction is required. -/
theorem nonnegative_of_killed_nonnegative (a : V → V → ℝ) (B : Finset V) (h : V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hi : cutIrreducible a)
    (hB : B.Nonempty) (hr : ∀ x, 0 ≤ killed a B h x) : ∀ x, 0 ≤ h x := by
  intro x
  by_contra hx
  have hx : h x < 0 := lt_of_not_ge hx
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image Finset.univ h ⟨x, Finset.mem_univ _⟩
  have hux : h u ≤ h x := hmin x (Finset.mem_univ _)
  have huneg : h u < 0 := lt_of_le_of_lt hux hx
  obtain ⟨y, hyB⟩ := hB
  have hy : 0 ≤ h y := by simpa [killed_apply, hyB] using hr y
  let A := Finset.univ.filter (fun v => h v = h u)
  have hmem : ∀ v, v ∈ A ↔ h v = h u := by intro v; simp [A]
  have hA : A.Nonempty := ⟨u, (hmem u).2 rfl⟩
  have hyA : y ∉ A := by intro hh; have := (hmem y).1 hh; linarith
  have hproper : A ≠ Finset.univ := by intro he; exact hyA (he ▸ Finset.mem_univ _)
  obtain ⟨v, hv, z, hz, hp⟩ := hi A hA hproper
  have hvmin := (hmem v).1 hv
  have hzmin : h u < h z := lt_of_le_of_ne (hmin z (Finset.mem_univ _)) (fun he => hz ((hmem z).2 he.symm))
  have hvy : v ∉ B := by
    intro hvB
    have hp : 0 ≤ h v := by simpa [killed_apply, hvB] using hr v
    linarith
  have hle : ∀ j ∈ (Finset.univ : Finset V), a v j * (h v - h j) ≤ 0 := by
    intro j hj; apply mul_nonpos_of_nonneg_of_nonpos (ha v j)
    rw [hvmin]; exact sub_nonpos.mpr (hmin j hj)
  have hterm : a v z * (h v - h z) < 0 := by
    apply mul_neg_of_pos_of_neg hp; rw [hvmin]; exact sub_neg.mpr hzmin
  have hs : (∑ j, a v j * (h v - h j)) < 0 := by
    calc
      _ = a v z * (h v - h z) + ∑ j ∈ Finset.univ.erase z, a v j * (h v - h j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      _ < 0 := add_neg_of_neg_of_nonpos hterm (Finset.sum_nonpos (fun j hj => hle j (Finset.mem_univ _)))
  have hrv := hr v
  simp only [killed_apply, hvy, ite_false] at hrv
  linarith

/-- The boundary-value generator is injective by applying the maximum principle twice. -/
theorem killed_injective (a : V → V → ℝ) (B : Finset V)
    (ha : ∀ x z, 0 ≤ a x z) (hi : cutIrreducible a) (hB : B.Nonempty) : Function.Injective (killed a B) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  have hz : killed a B h = 0 := LinearMap.mem_ker.mp hh
  have hp := nonnegative_of_killed_nonnegative a B h ha hi hB (by simp [hz])
  have hn := nonnegative_of_killed_nonnegative a B (-h) ha hi hB (by rw [map_neg, hz]; simp)
  ext x
  have hnx := hn x
  simp only [Pi.neg_apply] at hnx
  simp only [Pi.zero_apply]
  linarith [hp x]

/-- Existence and uniqueness of the finite Poisson boundary-value solution.
The right-hand side is the prescribed stationary mass off the target. -/
theorem exists_unique_dirichlet (a : V → V → ℝ) (w : V → ℝ) (B : Finset V)
    (ha : ∀ x z, 0 ≤ a x z) (hi : cutIrreducible a) (hw : ∀ x, 0 ≤ w x) (hB : B.Nonempty) :
    ∃! h : V → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ y ∈ B, h y = 0) ∧
      ∀ x ∉ B, (∑ z, a x z * (h x - h z)) = w x := by
  let rhs : V → ℝ := fun x => if x ∈ B then 0 else w x
  have hinj := killed_injective a B ha hi hB
  have hs : Function.Surjective (killed a B) := (LinearMap.injective_iff_surjective).mp hinj
  obtain ⟨h, hh⟩ := hs rhs
  have hpos : ∀ x, 0 ≤ h x := nonnegative_of_killed_nonnegative a B h ha hi hB (by
    intro x; rw [hh]; dsimp [rhs]; split <;> simp [hw])
  have hb : ∀ y ∈ B, h y = 0 := by
    intro y hy
    have he := congrFun hh y
    simpa [killed_apply, rhs, hy] using he
  have heq : ∀ x ∉ B, (∑ z, a x z * (h x - h z)) = w x := by
    intro x hx
    have he := congrFun hh x
    simpa [killed_apply, rhs, hx] using he
  refine ⟨h, ⟨hpos, hb, heq⟩, ?_⟩
  intro g ⟨_, gb, ge⟩
  apply hinj
  rw [hh]
  ext x
  by_cases hx : x ∈ B
  · simp [killed_apply, rhs, hx, gb x hx]
  · simp [killed_apply, rhs, hx, ge x hx]

end
end KiwiLean.S0001.KilledSet

#print axioms KiwiLean.S0001.KilledSet.exists_unique_dirichlet
