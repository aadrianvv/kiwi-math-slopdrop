module

public import KiwiLean.P6a.ContainersCount
public import Mathlib.Tactic.Choose

/-!
## Dense uniform hypergraph containers

The polynomial degree `containerExponent (r-1) ζ` records the cost of the
recursion for edges of size r. The ambient vertex count remains fixed
throughout, even as the available set shrinks.
-/
@[expose] public section
namespace KiwiLean.P6a
open Finset

/-- At each of at most ⌈2/ζ⌉ rounds, record a vertex and a container
in its link. The index is the edge size minus one. -/
noncomputable def containerExponent : ℕ → ℝ → ℕ
  | 0, _ => 0
  | k + 1, ζ => ⌈2 / ζ⌉₊ * (containerExponent k (ζ / 2) + 1)

namespace Containers

variable {V : Type*} [DecidableEq V] [Fintype V] {r d N P : ℕ} {ζ : ℝ}
    {H : Finset (Finset V)} {A : Finset V}

private def Sparse (H : Finset (Finset V)) (r : ℕ) (ζ : ℝ) (A : Finset V)
    (C : Finset (Finset V)) : Prop :=
  ∀ B ∈ C, B ⊆ A ∧ ((induced H B).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r

private def HasFamily (H : Finset (Finset V)) (r : ℕ) (ζ : ℝ) (A : Finset V) (N : ℕ) : Prop :=
  ∃ C : Finset (Finset V), C.card ≤ N ∧ Sparse H r ζ A C ∧
    ∀ I ⊆ A, Independent H I → ∃ B ∈ C, I ⊆ B

private lemma singletons (h : ∀ e ∈ H, e.card = 1) (hζ : 0 < ζ) (A : Finset V) :
    HasFamily H 1 ζ A 1 := by
  let L := A.filter fun v => ({v} : Finset V) ∉ H
  have he : induced H L = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨he, heL⟩ := mem_filter.mp he
    obtain ⟨v, rfl⟩ := card_eq_one.mp (h e he)
    exact (mem_filter.mp (heL (mem_singleton_self v))).2 he
  refine ⟨{L}, by simp, ?_, ?_⟩
  · intro B hB
    obtain rfl := mem_singleton.mp hB
    refine ⟨filter_subset _ _, ?_⟩
    rw [he, card_empty, Nat.cast_zero]
    positivity
  intro I hI hi
  refine ⟨L, mem_singleton_self _, fun v hv => mem_filter.mpr ⟨hI hv, ?_⟩⟩
  exact fun h => hi _ h (singleton_subset_iff.mpr hv)

/-- A single high-degree vertex labels a branch. First cover in the link,
then recurse on the resulting smaller vertex sets in the original graph. -/
private lemma branch (h : ∀ e ∈ H, e.card = r + 2)
    (links : ∀ v, HasFamily (link H A v) (r+1) (ζ/2) A P)
    (next : ∀ B : Finset V, (B.card : ℝ) + ζ/2 * Fintype.card V ≤ A.card →
      HasFamily H (r+2) ζ B N) (v : V) (hv : v ∈ A) :
    ∃ C : Finset (Finset V), C.card ≤ P*N ∧ Sparse H (r+2) ζ A C ∧
      ∀ I ⊆ A, Independent H I → v ∈ I → v ∉ low H A (r+1) ζ → ∃ B ∈ C, I ⊆ B := by
  by_cases hlow : v ∈ low H A (r+1) ζ
  · exact ⟨∅, by simp, fun _ h => (notMem_empty _ h).elim,
      fun _ _ _ _ h => (h hlow).elim⟩
  have high : ζ * (Fintype.card V : ℝ)^(r+1) < (link H A v).card :=
    lt_of_not_ge fun h => hlow (mem_filter.mpr ⟨hv, h⟩)
  obtain ⟨L, hL, sparse, cover⟩ := links v
  have aux (B : Finset V) (hB : B ∈ L) : HasFamily H (r+2) ζ B N :=
    next B (shrink h high (sparse B hB).1 (sparse B hB).2)
  unfold HasFamily at aux
  choose! C hc sp co using aux
  refine ⟨L.biUnion C, ?_, ?_, ?_⟩
  · exact (card_biUnion_le_card_mul L C N hc).trans (Nat.mul_le_mul_right _ hL)
  · intro U hU
    obtain ⟨B, hB, hUB⟩ := mem_biUnion.mp hU
    exact ⟨(sp B hB U hUB).1.trans (sparse B hB).1, (sp B hB U hUB).2⟩
  intro I hI hi hvI _
  obtain ⟨B, hB, hIB⟩ := cover I hI (independent_link hi hvI A)
  obtain ⟨U, hU, hIU⟩ := co B hB I hIB hi
  exact ⟨U, mem_biUnion.mpr ⟨B, hB, hU⟩, hIU⟩

private lemma node_count (M d p : ℕ) :
    M * ((M+1)^p * (M+1)^(d*(p+1))) + 1 ≤ (M+1)^((d+1)*(p+1)) := by
  have hp : 1 ≤ (M+1)^p * (M+1)^(d*(p+1)) := by
    exact Nat.succ_le_of_lt (by positivity)
  refine (Nat.add_le_add_left hp _).trans_eq ?_
  rw [Nat.succ_mul d, pow_add, pow_succ]
  ring

/-- At each node add one terminal container. The remaining branches
have a vertex of high degree in the independent set. -/
private lemma tree (h : ∀ e ∈ H, e.card = r + 2) (hζ : 0 < ζ)
    (p : ℕ) (links : ∀ (A : Finset V) v,
      HasFamily (link H A v) (r+1) (ζ/2) A ((Fintype.card V+1)^p)) (d : ℕ) :
    ∀ A : Finset V, (A.card : ℝ) ≤ d * (ζ/2 * Fintype.card V) →
      HasFamily H (r+2) ζ A ((Fintype.card V+1)^(d*(p+1))) := by
  induction d with
  | zero =>
    intro A hA
    have ha : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (by simpa using hA : A.card ≤ 0))
    let L := low H A (r+1) ζ
    refine ⟨{L}, by simp, ?_, ?_⟩
    · intro B hB
      obtain rfl := mem_singleton.mp hB
      exact ⟨filter_subset _ _, low_sparse h A hζ⟩
    intro I hI _
    exact ⟨L, mem_singleton_self _, hI.trans (by rw [ha]; exact empty_subset _)⟩
  | succ d ih =>
    intro A hA
    let N := (Fintype.card V+1)^(d*(p+1))
    have next (B : Finset V) (hs : (B.card : ℝ) + ζ/2 * Fintype.card V ≤ A.card) :
        HasFamily H (r+2) ζ B N := by
      apply ih
      rw [Nat.cast_succ] at hA
      linarith only [hs, hA]
    choose! C hc sp co using branch h (links A) next
    let L := low H A (r+1) ζ
    refine ⟨insert L (A.biUnion C), ?_, ?_, ?_⟩
    · have hsize := (card_biUnion_le_card_mul A C _ hc).trans
        (Nat.mul_le_mul_right _ (card_le_univ A))
      exact (card_insert_le _ _).trans
        ((Nat.add_le_add_right hsize 1).trans (node_count _ _ _))
    · intro U hU
      rcases mem_insert.mp hU with he | hu
      · subst U
        exact ⟨filter_subset _ _, low_sparse h A hζ⟩
      obtain ⟨v, hv, huv⟩ := mem_biUnion.mp hu
      exact sp v hv U huv
    intro I hI hi
    by_cases hL : I ⊆ L
    · exact ⟨L, mem_insert_self _ _, hL⟩
    obtain ⟨v, hv, hvL⟩ := not_subset.mp hL
    obtain ⟨U, hU, hIU⟩ := co v (hI hv) I hI hi hv hvL
    exact ⟨U, mem_insert_of_mem (mem_biUnion.mpr ⟨v, hI hv, hU⟩), hIU⟩

private lemma by_rank (r : ℕ) (hζ : 0 < ζ)
    (h : ∀ e ∈ H, e.card = r + 1) (A : Finset V) :
    HasFamily H (r+1) ζ A ((Fintype.card V+1)^containerExponent r ζ) := by
  induction r generalizing H ζ A with
  | zero =>
    rw [containerExponent, pow_zero]
    exact singletons h hζ A
  | succ r ih =>
    rw [containerExponent]
    refine tree h hζ _ (fun B v => ih (half_pos hζ) (link_uniform h B v) B) _ A ?_
    have hceil := (div_le_iff₀ hζ).mp (Nat.le_ceil (2/ζ))
    have hcard : (A.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ A)
    linarith only [hcard, mul_le_mul_of_nonneg_right hceil
      (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

end Containers
open Containers

/-- Dense hypergraph containers. A hypergraph is a finite family H of
r-element sets on a finite type V. Every independent set lies inside a
member of C, and each member induces at most ζ|V|^r edges. The degree
of the polynomial bound on the number of containers depends only on r, ζ. -/
theorem dense_containers {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ} {ζ : ℝ}
    (hr : 1 ≤ r) (hζ : 0 < ζ) (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r) :
    ∃ C : Finset (Finset V),
      C.card ≤ (Fintype.card V + 1)^containerExponent (r-1) ζ ∧
      (∀ B ∈ C, ((induced H B).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r) ∧
      ∀ I : Finset V, Independent H I → ∃ B ∈ C, I ⊆ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨C, hc, sp, co⟩ := Containers.by_rank k hζ h univ
  exact ⟨C, hc, fun B hB => (sp B hB).2, fun I => co I (subset_univ I)⟩

end KiwiLean.P6a
