cat: /tmp/kiwi-lean-dec22/formalization/S0007-POST-LAYER-AUDIT.md: No such file or directory

## Uncompiled source: CorridorSeal.lean

````lean
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! From a short-edge forcing rule to canonical maximal endpoint cliques.
This purely finite statement does not postulate anything about outsiders.
The forcing rule itself is the locally quantitative electrical conclusion;
it must be independently instantiated for a Kemeny maximizer. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common *closed* neighborhood of a clique seed, including the seed. -/
noncomputable def corridorSeal (G : SimpleGraph V) (P : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x ↦ ∀ p∈P, x=p ∨ G.Adj x p)

@[simp] lemma mem_corridorSeal {G : SimpleGraph V} {P : Finset V} {x : V} :
    x∈corridorSeal G P ↔ ∀ p∈P, x=p ∨ G.Adj x p := by
  classical simp [corridorSeal]

/-- If all pairs within two steps of C with k common neighbors are edges,
then the seal of any clique seed P ⊆ C of size at least k+2 is a clique.
Every outsider has strictly fewer than k neighbors in the *whole seal*,
not just the seed. Thus the bound survives arbitrarily small exceptions. -/
theorem corridorSeal_clique_and_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P : Finset V) (k : ℕ) (hk : 0<k) (hlarge : k+2≤P.card)
    (hPC : P⊆C) (hP : G.IsClique (P : Set V))
    (force : ∀ x y : V, (∃ a∈C, G.dist a x≤2) → (∃ b∈C, G.dist b y≤2) → x≠y →
      ∀ D : Finset V, k≤D.card → (∀ w∈D, G.Adj x w ∧ G.Adj y w) → G.Adj x y) :
    let A := corridorSeal G P
    P⊆A ∧ G.IsClique (A : Set V) ∧
      (∀ a∈P, ∀ x∈A, G.dist a x≤1) ∧
      (∀ z∉A, (A.filter (G.Adj z)).card<k) := by
  classical
  let A := corridorSeal G P
  change P⊆A ∧ G.IsClique (A : Set V) ∧ _ ∧ _
  have sub : P⊆A := by
    intro x hx
    apply mem_corridorSeal.mpr
    intro p hp
    by_cases h : x=p
    · exact Or.inl h
    · exact Or.inr (hP hx hp h)
  have near (p : V) (hp : p∈P) (x : V) (hx : x∈A) : G.dist p x≤1 := by
    rcases mem_corridorSeal.mp hx p hp with h|h
    · subst x; simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h.symm).le
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<P.card)
  have near₂ (x : V) (hx : x∈A) : ∃ a∈C,G.dist a x≤2 :=
    ⟨p,hPC hp,(near p hp x hx).trans (by decide)⟩
  have clique : G.IsClique (A : Set V) := by
    intro x hx y hy hxy
    let D := (P.erase x).erase y
    have big : k≤D.card := by
      have h₁ := Finset.pred_card_le_card_erase (s:=P) (a:=x)
      have h₂ := Finset.pred_card_le_card_erase (s:=P.erase x) (a:=y)
      dsimp only [D]; omega
    apply force x y (near₂ x hx) (near₂ y hy) hxy D big
    intro w hw
    obtain ⟨hwy,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hwP⟩ := mem_erase.mp hw'
    exact ⟨(mem_corridorSeal.mp hx w hwP).resolve_left hwx.symm,
      (mem_corridorSeal.mp hy w hwP).resolve_left hwy.symm⟩
  refine ⟨sub,clique,near,?_⟩
  intro z hz
  let D := A.filter (G.Adj z)
  change D.card<k
  by_contra! hbig
  have hy : ¬ ∀ y∈P,z=y ∨ G.Adj z y := fun h ↦ hz (mem_corridorSeal.mpr h)
  push_neg at hy
  obtain ⟨y,hy,hzy,hnot⟩ := hy
  obtain ⟨w,hw⟩ := card_pos.mp (hk.trans_le hbig)
  obtain ⟨hwA,hzw⟩ := mem_filter.mp hw
  have nearz : G.dist y z≤2 := by
    have h₁ := near y hy w hwA
    have h₂ := hzw.symm.reachable.dist_triangle_right y
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hzw.symm] at h₂
    omega
  apply hnot
  apply force z y ⟨y,hPC hy,nearz⟩ (near₂ y (sub hy)) hzy D hbig
  intro u hu
  obtain ⟨huA,hzu⟩ := mem_filter.mp hu
  have hyu : y≠u := by
    rintro rfl
    exact hnot hzu
  exact ⟨hzu,clique (sub hy) huA hyu⟩

#print axioms corridorSeal_clique_and_cap
end KiwiLean.S0007

````
