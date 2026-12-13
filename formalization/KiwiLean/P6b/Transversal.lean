import KiwiLean.P6a.Mismatch
import KiwiLean.P6a.GraphEntropyBasic
import Mathlib

/-! P6b §1: deterministic trimming and a greedy transversal in selected
parts. The edit count is P6a's ordered-pair mismatch, not half of it. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def crossMiss (G : SimpleGraph V) (c : V → I) (x : V) : Finset V :=
  univ.filter (fun y ↦ c x ≠ c y ∧ ¬G.Adj x y)

def crossBad (G : SimpleGraph V) (c : V → I) (Δ : ℕ) : Finset V :=
  univ.filter (fun x ↦ Δ < (crossMiss G c x).card)

def editRadius (G : SimpleGraph V) (c : V → I) : ℕ :=
  Nat.sqrt (mismatch G.Adj (fun x y ↦ c x ≠ c y))

@[simp] theorem mem_crossMiss {G : SimpleGraph V} {c : V → I} {x y : V} :
    y ∈ crossMiss G c x ↔ c x ≠ c y ∧ ¬G.Adj x y := by
  simp [crossMiss]

@[simp] theorem mem_crossBad {G : SimpleGraph V} {c : V → I} {x : V} {Δ : ℕ} :
    x ∈ crossBad G c Δ ↔ Δ < (crossMiss G c x).card := by
  simp [crossBad]

theorem sum_crossMiss_le (G : SimpleGraph V) (c : V → I) :
    (∑ x, (crossMiss G c x).card) ≤ mismatch G.Adj (fun x y ↦ c x ≠ c y) := by
  let M := univ.filter (fun p : V × V ↦ c p.1 ≠ c p.2 ∧ ¬G.Adj p.1 p.2)
  have he : (∑ x, (crossMiss G c x).card) = M.card := by
    simp only [crossMiss,M,Finset.card_filter,Fintype.sum_prod_type]
  rw [he,mismatch]
  apply Finset.card_le_card
  rintro ⟨x,y⟩ h
  have hh : c x ≠ c y ∧ ¬ G.Adj x y := (mem_filter.mp h).2
  exact mem_differences.mpr (fun hxy ↦ hh.2 (hxy.mpr hh.1))

theorem crossBad_cost (G : SimpleGraph V) (c : V → I) (Δ : ℕ) :
    (Δ+1)*(crossBad G c Δ).card ≤ mismatch G.Adj (fun x y ↦ c x ≠ c y) := by
  calc
    _ = ∑ _ ∈ crossBad G c Δ, (Δ+1) := by
      rw [Finset.sum_const_nat (m := Δ+1) (fun _ _ ↦ rfl),Nat.mul_comm]
    _ ≤ ∑ x ∈ crossBad G c Δ, (crossMiss G c x).card :=
      Finset.sum_le_sum (fun _ hx ↦ Nat.succ_le_of_lt (mem_crossBad.mp hx))
    _ ≤ ∑ x, (crossMiss G c x).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ _ := sum_crossMiss_le G c

/-- One square root suffices both for the number removed and for all
remaining missing cross degrees. -/
theorem trim_crossBad (G : SimpleGraph V) (c : V → I) :
    (crossBad G c (editRadius G c)).card ≤ editRadius G c := by
  let D := editRadius G c
  have h : mismatch G.Adj (fun x y ↦ c x ≠ c y) < (D+1)^2 := Nat.lt_succ_sqrt' _
  by_contra hn
  have hb : D+1 ≤ (crossBad G c D).card := Nat.succ_le_of_lt (lt_of_not_ge hn)
  have hh := Nat.mul_le_mul_left (D+1) hb
  rw [← sq] at hh
  exact h.not_ge (hh.trans (crossBad_cost G c D))

theorem radius_le_of_mismatch (G : SimpleGraph V) (c : V → I) {δ : ℝ} (hd : 0 ≤ δ)
    (h : (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card V:ℝ)^2) :
    (editRadius G c:ℝ) ≤ δ * Fintype.card V := by
  have hs : (editRadius G c:ℝ)^2 ≤ (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) := by
    exact_mod_cast Nat.sqrt_le' (mismatch G.Adj (fun x y ↦ c x ≠ c y))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hs.trans h

/-- Candidates that cannot be added to the already chosen vertices. -/
def blocked (G : SimpleGraph V) (A T : Finset V) : Finset V :=
  A.filter (fun x ↦ ∃ y ∈ T, ¬G.Adj x y)

theorem blocked_card_le (G : SimpleGraph V) (c : V → I) (A T : Finset V) (Δ : ℕ)
    (hcol : ∀ y ∈ T, ∀ x ∈ A, c y ≠ c x)
    (hdeg : ∀ y ∈ T, (crossMiss G c y).card ≤ Δ) :
    (blocked G A T).card ≤ T.card * Δ := by
  have hsub : blocked G A T ⊆ T.biUnion (crossMiss G c) := by
    intro x hx
    obtain ⟨hx,y,hy,hn⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨y,hy,mem_crossMiss.mpr
      ⟨hcol y hy x hx,fun h ↦ hn h.symm⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul T _ _ hdeg)

variable [DecidableEq V] [Nonempty V]

/-- At step j, at most jΔ candidates are blocked. Only vertices in the
specified candidate sets are required to have small missing cross degree. -/
theorem greedy_transversal (G : SimpleGraph V) (c : V → I) (S : Finset I)
    (A : I → Finset V) (Δ : ℕ)
    (hcol : ∀ i ∈ S, ∀ x ∈ A i, c x = i)
    (hdeg : ∀ i ∈ S, ∀ x ∈ A i, (crossMiss G c x).card ≤ Δ)
    (hsize : ∀ i ∈ S, (S.card-1)*Δ < (A i).card) :
    ∃ f : I → V, (∀ i ∈ S, f i ∈ A i) ∧ G.IsClique (↑(S.image f) : Set V) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ Classical.arbitrary V,by simp,?_⟩
    rw [Finset.image_empty,Finset.coe_empty]
    exact SimpleGraph.isClique_empty
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_sub_cancel] at hsize
    obtain ⟨f,hf,hcl⟩ := ih
      (fun j hj ↦ hcol j (mem_insert_of_mem hj))
      (fun j hj ↦ hdeg j (mem_insert_of_mem hj))
      (fun j hj ↦ (Nat.mul_le_mul_right Δ (Nat.sub_le S.card 1)).trans_lt
        (hsize j (mem_insert_of_mem hj)))
    have hh : (blocked G (A i) (S.image f)).card ≤ (S.image f).card * Δ := by
      apply blocked_card_le G c
      · intro y hy x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        rw [hcol j (mem_insert_of_mem hj) _ (hf j hj),hcol i (mem_insert_self _ _) _ hx]
        exact fun h ↦ hi (h ▸ hj)
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact hdeg j (mem_insert_of_mem hj) _ (hf j hj)
    have hlt : (blocked G (A i) (S.image f)).card < (A i).card :=
      (hh.trans (Nat.mul_le_mul_right Δ card_image_le)).trans_lt
        (hsize i (mem_insert_self _ _))
    obtain ⟨x,hx,hfree⟩ := Finset.not_subset.mp
      (show ¬ A i ⊆ blocked G (A i) (S.image f) from fun h ↦ hlt.not_ge (card_le_card h))
    let g (j : I) := if j = i then x else f j
    have hg (j : I) (hj : j ∈ S) : g j = f j :=
      ite_eq_right (show j ≠ i from fun h ↦ hi (h ▸ hj))
    have hgi : g i = x := ite_eq_left rfl
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [hgi]
      · rw [hg _ hj]
        exact hf _ hj
    · have he : S.image g = S.image f := Finset.image_congr hg
      rw [Finset.image_insert,hgi,he,Finset.coe_insert]
      apply SimpleGraph.IsClique.insert hcl
      intro y hy _
      by_contra hn
      exact hfree (mem_filter.mpr ⟨hx,y,hy,hn⟩)

/-- Edit-only version: for s selected parts it suffices to have strictly
more than s floor(sqrt(mismatch)) candidates in each. -/
theorem transversal_of_edits (G : SimpleGraph V) (c : V → I) (S : Finset I)
    (A : I → Finset V) (hcol : ∀ i ∈ S, ∀ x ∈ A i, c x = i)
    (hsize : ∀ i ∈ S, S.card * editRadius G c < (A i).card) :
    ∃ f : I → V, (∀ i ∈ S, f i ∈ A i) ∧ G.IsClique (↑(S.image f) : Set V) := by
  let D := editRadius G c
  let E := crossBad G c D
  let B (i : I) := A i \ E
  have hs (i : I) (hi : i ∈ S) : (S.card-1)*D < (B i).card := by
    have hp : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    have he : S.card*D = (S.card-1)*D + D := by
      rw [← Nat.succ_mul,show (S.card-1).succ = S.card by omega]
    have h₁ : E.card ≤ D := trim_crossBad G c
    have h₂ : (A i).card ≤ (B i).card + E.card := Finset.card_le_card_sdiff_add_card
    have h₃ : S.card*D < (A i).card := hsize i hi
    omega
  obtain ⟨f,hf,hcl⟩ := greedy_transversal G c S B D
    (fun i hi x hx ↦ hcol i hi x (mem_sdiff.mp hx).1)
    (fun _ _ _ hx ↦ le_of_not_gt (fun h ↦ (mem_sdiff.mp hx).2 (mem_crossBad.mpr h))) hs
  exact ⟨f,fun i hi ↦ (mem_sdiff.mp (hf i hi)).1,hcl⟩

#print axioms trim_crossBad
#print axioms greedy_transversal
#print axioms transversal_of_edits
end
end KiwiLean.P6b
