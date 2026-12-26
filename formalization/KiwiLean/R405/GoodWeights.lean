import KiwiLean.R405.MaximumWeight
import Mathlib.Tactic

/-! # R405: positive Euler characteristic, goodness and equivariant enlargement

For a finite positive weight, goodness excludes a single cone point and requires equal
orders if there are precisely two. We construct the actual largest good compatible
weight from strict Euler positivity and the absence of exceptional points. -/

namespace KiwiLean.R405
open Set

/-- On finite supports: empty, two equal marks, or at least three. -/
def GoodWeight {X : Type*} (u : X → ℕ) : Prop :=
  (marks u).ncard ≠ 1 ∧ ((marks u).ncard ≤ 2 →
    ∀ x ∈ marks u, ∀ y ∈ marks u, u x = u y)

theorem lcm_marks {X : Type*} (u v : X → ℕ) :
    marks (fun x => Nat.lcm (u x) (v x)) = marks u ∪ marks v := by
  ext x
  change Nat.lcm (u x) (v x) ≠ 1 ↔ u x ≠ 1 ∨ v x ≠ 1
  constructor
  · intro hn; by_contra! h
    exact hn (by simp [h.1, h.2])
  · rintro (hu | hv) he
    · exact hu (Nat.dvd_one.mp (he ▸ Nat.dvd_lcm_left (u x) (v x)))
    · exact hv (Nat.dvd_one.mp (he ▸ Nat.dvd_lcm_right (u x) (v x)))

private theorem small_good_const {X : Type*} {u : X → ℕ} (h : GoodWeight u)
    (hu : (marks u).Finite) {T : Set X} (hT : T.Finite) (hs : marks u ⊆ T)
    (hc : T.ncard ≤ 2) {x y : X} (hx : x ∈ T) (hy : y ∈ T) : u x = u y := by
  by_cases hn : (marks u).Nonempty
  · have hh := (ncard_pos hu).2 hn
    have hc' := h.1
    have htwo : 2 ≤ (marks u).ncard := by omega
    have he := eq_of_subset_of_ncard_le hs (hc.trans htwo) hT
    apply h.2 ((ncard_le_ncard hs hT).trans hc)
    · rwa [he]
    · rwa [he]
  · have hnx : u x = 1 := by by_contra h'; exact hn ⟨x, h'⟩
    have hny : u y = 1 := by by_contra h'; exact hn ⟨y, h'⟩
    exact hnx.trans hny.symm

theorem good_lcm {X : Type*} {u v : X → ℕ} (huf : (marks u).Finite)
    (hvf : (marks v).Finite) (hu : GoodWeight u) (hv : GoodWeight v) :
    GoodWeight (fun x => Nat.lcm (u x) (v x)) := by
  let T := marks u ∪ marks v
  have hT : T.Finite := huf.union hvf
  have hlu : marks u ⊆ T := subset_union_left
  have hlv : marks v ⊆ T := subset_union_right
  unfold GoodWeight
  rw [lcm_marks]
  constructor
  · intro hone
    change T.ncard = 1 at hone
    obtain ⟨x, hx⟩ := (ncard_pos hT).1 (show 0 < T.ncard from hone ▸ Nat.zero_lt_one)
    rcases hx with hx | hx
    · have h1 := ncard_ne_zero_of_mem hx huf
      have h2 := ncard_le_ncard hlu hT
      exact hu.1 (by omega)
    · have h1 := ncard_ne_zero_of_mem hx hvf
      have h2 := ncard_le_ncard hlv hT
      exact hv.1 (by omega)
  · intro hc x hx y hy
    exact congrArg₂ Nat.lcm (small_good_const hu huf hT hlu hc hx hy)
      (small_good_const hv hvf hT hlv hc hx hy)

/-- Euler characteristic of the sphere with these local orders. -/
noncomputable def orbChi {X : Type*} (u : X → ℕ) (hu : (marks u).Finite) : ℝ :=
  2 - ∑ x ∈ hu.toFinset, (1 - 1 / (u x : ℝ))

theorem at_most_three_marks {X : Type*} (u : X → ℕ) (hu : (marks u).Finite)
    (hp : ∀ x, 0 < u x) (hchi : 0 < orbChi u hu) : (marks u).ncard ≤ 3 := by
  classical
  let S := hu.toFinset
  have hhalf (x : X) (hx : x ∈ S) : (1 : ℝ) / 2 ≤ 1 - 1 / (u x : ℝ) := by
    have hn : u x ≠ 1 := (hu.mem_toFinset.mp hx : x ∈ marks u)
    have hpos := hp x
    have h2 : (2 : ℝ) ≤ u x := by exact_mod_cast (show 2 ≤ u x by omega)
    have hinv : (1 : ℝ) / u x ≤ 1 / 2 := by gcongr
    linarith
  have hsum := Finset.sum_le_sum hhalf
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change 0 < 2 - ∑ x ∈ S, (1 - 1 / (u x : ℝ)) at hchi
  have hllt : (S.card : ℝ) < 4 := by linarith
  have hnat : S.card < 4 := by exact_mod_cast hllt
  rw [ncard_eq_toFinset_card _ hu]
  exact (show S.card ≤ 3 by omega)

/-- The literal class of good compatible weights from the manuscript. -/
def Admissible {X : Type*} (g : X → X) (e u : X → ℕ) : Prop :=
  (∀ x, 0 < u x) ∧ (marks u).Finite ∧ GoodWeight u ∧ Compatible g e u

theorem largest_good_weight {X : Type*} (g : X → X) (e : X → ℕ) (he : ∀ x, 0 < e x)
    (hback : ∀ y : X, {x | ∃ n : ℕ, (g^[n]) x = y}.Infinite)
    (hchi : ∀ u, (h : Admissible g e u) → 0 < orbChi u h.2.1) :
    ∃! b, Admissible g e b ∧ ∀ u, Admissible g e u → WeightDvd u b := by
  let A : Set (X → ℕ) := {u | Admissible g e u}
  have hone : marks (fun _ : X => (1 : ℕ)) = ∅ := by ext; simp [marks]
  have hA : A.Nonempty := by
    refine ⟨fun _ => 1, fun _ => Nat.one_pos, ?_, ?_, ?_⟩
    · rw [hone]; exact finite_empty
    · simp [GoodWeight, hone]
    · intro x; exact one_dvd _
  have hdir (u : X → ℕ) (hu : u ∈ A) (v : X → ℕ) (hv : v ∈ A) :
      ∃ w ∈ A, WeightDvd u w ∧ WeightDvd v w := by
    refine ⟨(fun x => Nat.lcm (u x) (v x)), ?_,
      fun x => Nat.dvd_lcm_left _ _, fun x => Nat.dvd_lcm_right _ _⟩
    refine ⟨fun x => Nat.lcm_pos (hu.1 x) (hv.1 x), ?_,
      good_lcm hu.2.1 hv.2.1 hu.2.2.1 hv.2.2.1, compatible_lcm hu.2.2.2 hv.2.2.2⟩
    rw [lcm_marks]; exact hu.2.1.union hv.2.1
  obtain ⟨b, hb, hmax⟩ := largest_compatible_weight g e he hback hA hdir
    (fun _ hu => hu.1) (fun _ hu => hu.2.2.2) (fun _ hu => hu.2.1)
    (fun u hu => at_most_three_marks u hu.2.1 hu.1 (hchi u hu))
  refine ⟨b, ⟨hb, hmax⟩, ?_⟩
  intro c hc
  funext x
  exact Nat.dvd_antisymm (hmax c hc.1 x) (hc.2 b hb x)

/-- A symmetry of the admissible family fixes the largest weight pointwise along its orbits. -/
theorem largest_weight_involutive {X : Type*} {A : Set (X → ℕ)} {b : X → ℕ} (hb : b ∈ A)
    (hm : ∀ u ∈ A, WeightDvd u b) (σ : X → X) (hσ : Function.Involutive σ)
    (hs : ∀ u ∈ A, (fun x => u (σ x)) ∈ A) (x : X) : b (σ x) = b x := by
  have h := hm _ (hs b hb)
  exact Nat.dvd_antisymm (h x) (by simpa only [hσ x] using h (σ x))

#print axioms largest_good_weight
#print axioms largest_weight_involutive
end KiwiLean.R405
