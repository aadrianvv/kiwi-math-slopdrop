import KiwiLean.S0001.CutRates
import KiwiLean.S0001.Poisson
import Mathlib.Logic.Relation

/-! Generator, stationarity and path-irreducibility bridge for the finite
Dirichlet hitting comparison. -/

open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def jumpRates (Q : V → V → ℝ) (x z : V) : ℝ :=
  if x = z then 0 else Q x z

def IsGenerator (Q : V → V → ℝ) : Prop :=
  (∀ x z, x ≠ z → 0 ≤ Q x z) ∧ (∀ x, ∑ z, Q x z = 0)

def IsStationary (w : V → ℝ) (Q : V → V → ℝ) : Prop :=
  ∀ z, ∑ x, w x * Q x z = 0

def PathIrreducible (q : V → V → ℝ) : Prop :=
  ∀ x z, Relation.ReflTransGen (fun x z ↦ 0 < q x z) x z

lemma pathIrreducible_cut (q : V → V → ℝ) (hi : PathIrreducible q) :
    Poisson.cutIrreducible q := by
  intro A hne hproper
  by_contra hn
  push Not at hn
  obtain ⟨x, hx⟩ := hne
  have hc : ∃ z, z ∉ A := by
    by_contra! h
    apply hproper
    ext z
    simp [h z]
  obtain ⟨z, hz⟩ := hc
  have hclosed : ∀ {v}, Relation.ReflTransGen (fun u v ↦ 0 < q u v) x v → v ∈ A := by
    intro v hr
    induction hr with
    | refl => exact hx
    | tail _ hstep ih =>
      by_contra hnot
      exact (not_lt_of_ge (hn _ ih _ hnot)) hstep
  exact hz (hclosed (hi x z))

lemma cutIrreducible_path (q : V → V → ℝ) (hi : Poisson.cutIrreducible q) :
    PathIrreducible q := by
  classical
  intro x z
  let A : Finset V := univ.filter (fun v ↦ Relation.ReflTransGen (fun x z ↦ 0 < q x z) x v)
  have he : ∀ v, v ∈ A ↔ Relation.ReflTransGen (fun x z ↦ 0 < q x z) x v := by
    intro v
    simp [A]
  have hne : A.Nonempty := ⟨x, (he x).2 Relation.ReflTransGen.refl⟩
  have hall : A = univ := by
    by_contra hn
    obtain ⟨u, hu, v, hv, hp⟩ := hi A hne hn
    exact hv ((he v).2 ((he u).1 hu |>.tail hp))
  exact (he z).1 (hall ▸ mem_univ z)

lemma jumpRates_nonneg (Q : V → V → ℝ) (hQ : IsGenerator Q) :
    ∀ x z, 0 ≤ jumpRates Q x z := by
  intro x z
  by_cases hx : x = z
  · simp [jumpRates, hx]
  · simpa [jumpRates, hx] using hQ.1 x z hx

lemma jumpRates_stationary (Q : V → V → ℝ) (w : V → ℝ)
    (hQ : IsGenerator Q) (hstat : IsStationary w Q) :
    rateStationary w (jumpRates Q) := by
  intro x
  have hout : (∑ z, jumpRates Q x z) = -Q x x := by
    rw [← Finset.sum_erase_add univ _ (mem_univ x)]
    have hh := hQ.2 x
    rw [← Finset.sum_erase_add univ _ (mem_univ x)] at hh
    have he : ∑ z ∈ univ.erase x, jumpRates Q x z = ∑ z ∈ univ.erase x, Q x z := by
      exact Finset.sum_congr rfl fun z hz ↦ by
        simp [jumpRates, (Finset.ne_of_mem_erase hz).symm]
    rw [he]
    rw [show jumpRates Q x x = 0 by simp [jumpRates], add_zero]
    linarith
  have hin : (∑ z, w z * jumpRates Q z x) = -(w x * Q x x) := by
    rw [← Finset.sum_erase_add univ _ (mem_univ x)]
    have he : (∑ z ∈ univ.erase x, w z * jumpRates Q z x) =
        ∑ z ∈ univ.erase x, w z * Q z x := by
      exact Finset.sum_congr rfl fun z hz ↦ by
        simp [jumpRates, Finset.ne_of_mem_erase hz]
    rw [he]
    have hh := hstat x
    rw [← Finset.sum_erase_add univ _ (mem_univ x)] at hh
    rw [show jumpRates Q x x = 0 by simp [jumpRates], mul_zero, add_zero]
    linarith
  rw [hout, hin, mul_neg]

omit [DecidableEq V] in
lemma jumpFlow_irreducible (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hi : Poisson.cutIrreducible q) :
    Poisson.cutIrreducible (jumpFlow w q) := by
  intro A hA hn
  obtain ⟨x, hx, z, hz, hp⟩ := hi A hA hn
  exact ⟨x, hx, z, hz, mul_pos (hw x) hp⟩

omit [DecidableEq V] in
lemma symmetricPart_irreducible (a : V → V → ℝ) (ha : ∀ x z, 0 ≤ a x z)
    (hi : Poisson.cutIrreducible a) :
    Poisson.cutIrreducible (symmetricPart a) := by
  intro A hA hn
  obtain ⟨x, hx, z, hz, hp⟩ := hi A hA hn
  refine ⟨x, hx, z, hz, ?_⟩
  unfold symmetricPart
  exact div_pos (add_pos_of_pos_of_nonneg hp (ha z x)) (by norm_num)

omit [DecidableEq V] in
lemma dirichlet_to_rateDirichlet (w h : V → ℝ) (q : V → V → ℝ)
    (y : V) (hw : ∀ x, 0 < w x) (hd : dirichlet (jumpFlow w q) w h y) :
    rateDirichlet q h y := by
  refine ⟨hd.1, ?_⟩
  intro x hx
  have he := hd.2 x hx
  simp only [jumpFlow, mul_assoc, ← Finset.mul_sum] at he
  exact (mul_left_cancel₀ (ne_of_gt (hw x))) (by simpa using he)

lemma rate_exists_dirichlet (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hq : ∀ x z, 0 ≤ q x z)
    (hi : Poisson.cutIrreducible q) :
    ∃ h : V → V → ℝ, (∀ y x, 0 ≤ h y x) ∧ ∀ y, rateDirichlet q (h y) y := by
  have ha : ∀ x z, 0 ≤ jumpFlow w q x z :=
    fun x z ↦ mul_nonneg (hw x).le (hq x z)
  have hwi := jumpFlow_irreducible w q hw hi
  have hh : ∀ y, ∃ h : V → ℝ, (∀ x, 0 ≤ h x) ∧ rateDirichlet q h y := by
    intro y
    obtain ⟨h, ⟨h0, hb, hd⟩, _⟩ :=
      Poisson.exists_unique_dirichlet (jumpFlow w q) w y ha hwi (fun x ↦ (hw x).le)
    exact ⟨h, h0, dirichlet_to_rateDirichlet w h q y hw ⟨hb, hd⟩⟩
  choose h h0 hd using hh
  exact ⟨h, h0, hd⟩

lemma reversibleRate_exists_dirichlet (w : V → ℝ) (q : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hq : ∀ x z, 0 ≤ q x z)
    (hi : Poisson.cutIrreducible q) :
    ∃ h : V → V → ℝ, (∀ y x, 0 ≤ h y x) ∧ ∀ y, rateDirichlet (revRate w q) (h y) y := by
  have ha : ∀ x z, 0 ≤ jumpFlow w q x z :=
    fun x z ↦ mul_nonneg (hw x).le (hq x z)
  have hs : ∀ x z, 0 ≤ symmetricPart (jumpFlow w q) x z := by
    intro x z
    unfold symmetricPart
    exact div_nonneg (add_nonneg (ha x z) (ha z x)) (by norm_num)
  have hsi := symmetricPart_irreducible (jumpFlow w q) ha (jumpFlow_irreducible w q hw hi)
  have hh : ∀ y, ∃ h : V → ℝ, (∀ x, 0 ≤ h x) ∧ rateDirichlet (revRate w q) h y := by
    intro y
    obtain ⟨h, ⟨h0, hb, hd⟩, _⟩ :=
      Poisson.exists_unique_dirichlet (symmetricPart (jumpFlow w q)) w y hs hsi
        (fun x ↦ (hw x).le)
    have hD : dirichlet (jumpFlow w (revRate w q)) w h y := by
      rw [revRate_flow w q hw]
      exact ⟨hb, hd⟩
    exact ⟨h, h0, dirichlet_to_rateDirichlet w h (revRate w q) y hw hD⟩
  choose h h0 hd using hh
  exact ⟨h, h0, hd⟩

/-- The signed row-sum-zero generator formulation. Both families of Poisson
solutions actually exist by irreducibility, and the bound applies to all of
them. The finite expected hitting-time interpretation is a separate bridge. -/
theorem signed_generator_hitting (Q : V → V → ℝ) (w : V → ℝ)
    (hQ : IsGenerator Q) (hw : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hstat : IsStationary w Q) (hi : PathIrreducible (jumpRates Q))
    (h : V → V → ℝ) (hd : ∀ y, rateDirichlet (jumpRates Q) (h y) y)
    (H : ℝ) (hHpos : 0 < H) (hH : ∀ y x, h y x ≤ H) :
    ∃ hs : V → V → ℝ, (∀ y, rateDirichlet (revRate w (jumpRates Q)) (hs y) y) ∧
      (∀ y x, hs y x ≤ 2 * H * ((Fintype.card V : ℝ) - 1)) := by
  have hq := jumpRates_nonneg Q hQ
  obtain ⟨hs, _, hsd⟩ := reversibleRate_exists_dirichlet w (jumpRates Q) hw hq
    (pathIrreducible_cut _ hi)
  refine ⟨hs, hsd, ?_⟩
  exact reversibilized_rate_hitting_bound w (jumpRates Q) hw hsum hq
    (jumpRates_stationary Q w hQ hstat) h hs H hHpos hH hd hsd


/-- For a signed finite irreducible generator on at least two states, both
    hitting Poisson families exist. The original maximum is attained and is
    positive, and the symmetrized maximum is bounded by the stated linear
    factor. This is the deterministic endpoint of Section 1. -/
theorem signed_generator_hitting_max (Q : V → V → ℝ) (w : V → ℝ)
    (hQ : IsGenerator Q) (hw : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hstat : IsStationary w Q) (hi : PathIrreducible (jumpRates Q))
    (hne : ∃ x y : V, x ≠ y) :
    ∃ (h hs : V → V → ℝ) (H : ℝ),
      (∀ y, rateDirichlet (jumpRates Q) (h y) y) ∧
      (∀ y, rateDirichlet (revRate w (jumpRates Q)) (hs y) y) ∧
      (0 < H) ∧ (∃ x y, H = h y x) ∧
      (∀ y x, h y x ≤ H) ∧
      (∀ y x, hs y x ≤ 2 * H * ((Fintype.card V : ℝ) - 1)) := by
  obtain ⟨x, y, hxy⟩ := hne
  have hq := jumpRates_nonneg Q hQ
  obtain ⟨h, h0, hd⟩ := rate_exists_dirichlet w (jumpRates Q) hw hq
    (pathIrreducible_cut _ hi)
  obtain ⟨⟨u,v⟩, _, hmax⟩ := Finset.exists_max_image (univ : Finset (V × V))
    (fun p ↦ h p.1 p.2) ⟨(x,y), mem_univ _⟩
  let H := h u v
  have hH : ∀ y x, h y x ≤ H := fun y x ↦ hmax (y,x) (mem_univ _)
  have hp : 0 < h y x := by
    by_contra! hnp
    have hz : h y x = 0 := le_antisymm hnp (h0 y x)
    have hpoisson := (hd y).2 x hxy
    have hle : (∑ z, jumpRates Q x z * (h y x - h y z)) ≤ 0 := by
      exact Finset.sum_nonpos fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos (hq x z)
        (sub_nonpos.mpr (by rw [hz]; exact h0 y z))
    rw [hpoisson] at hle
    linarith
  have hHp : 0 < H := hp.trans_le (hH y x)
  obtain ⟨hs, hsd, hbound⟩ := signed_generator_hitting Q w hQ hw hsum hstat hi
    h hd H hHp hH
  exact ⟨h, hs, H, hd, hsd, hHp, ⟨v,u,rfl⟩, hH, hbound⟩

end KiwiLean.S0001.Cut

#print axioms KiwiLean.S0001.Cut.signed_generator_hitting

#print axioms KiwiLean.S0001.Cut.signed_generator_hitting_max
