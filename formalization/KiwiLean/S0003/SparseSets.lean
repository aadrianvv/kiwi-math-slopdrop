import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite mesh and a symmetric neighbourhood of each label.
The insertion/deletion identity counts separated subsets with one
distinguished point. It also works for a mesh with coincident sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

variable {α : Type*} [LinearOrder α]

structure Mesh (α : Type*) where
  sites : Finset α
  around : α → Finset α
  self : ∀ i, i ∈ around i
  symm : ∀ {i j}, i ∈ around j → j ∈ around i

namespace Mesh

variable (G : Mesh α)

def Apart (t : Finset α) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ G.around i

def layer (k : ℕ) : Finset (Finset α) := by
  classical
  exact (G.sites.powersetCard k).filter G.Apart

def freshSites (t : Finset α) := G.sites \ t.biUnion G.around

omit [LinearOrder α] in
lemma layer_mem {t : Finset α} {k : ℕ} :
    t ∈ G.layer k ↔ (t ⊆ G.sites ∧ t.card = k) ∧ G.Apart t := by
  classical
  simp only [layer,Finset.mem_filter,Finset.mem_powersetCard]

omit [LinearOrder α] in
lemma layer_zero : G.layer 0 = {∅} := by
  ext t
  rw [layer_mem,Finset.mem_singleton,Finset.card_eq_zero]
  constructor
  · exact fun h => h.1.2
  rintro rfl
  simp [Apart]

omit [LinearOrder α] in
lemma layer_size (k : ℕ) : (G.layer k).card ≤ G.sites.card ^ k := by
  apply (Finset.card_le_card (show G.layer k ⊆ G.sites.powersetCard k from
    fun _ h => Finset.mem_powersetCard.mpr (G.layer_mem.mp h).1)).trans
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_pow _ _

lemma freshSites_fresh {t : Finset α} {i : α} (b : i ∈ G.freshSites t) : i ∉ t := by
  intro hi
  exact (Finset.mem_sdiff.mp b).2 (Finset.mem_biUnion.mpr ⟨i,hi,G.self i⟩)

lemma extend {t : Finset α} {k : ℕ} {i : α} (a : t ∈ G.layer k) (b : i ∈ G.freshSites t) :
    insert i t ∈ G.layer (k+1) := by
  obtain ⟨⟨c,l⟩,s⟩ := G.layer_mem.mp a
  obtain ⟨p,h⟩ := Finset.mem_sdiff.mp b
  refine G.layer_mem.mpr ⟨⟨Finset.insert_subset p c,by
    rw [Finset.card_insert_of_notMem (G.freshSites_fresh b),l]⟩,?_⟩
  intro x hx y hy d g
  rcases Finset.mem_insert.mp hx with rfl|u
  · exact h (Finset.mem_biUnion.mpr ⟨y,Finset.mem_of_mem_insert_of_ne hy d.symm,G.symm g⟩)
  rcases Finset.mem_insert.mp hy with rfl|v
  · exact h (Finset.mem_biUnion.mpr ⟨x,u,g⟩)
  exact s x u y v d g

lemma delete {t : Finset α} {k : ℕ} {i : α} (a : t ∈ G.layer (k+1)) (b : i ∈ t) :
    t.erase i ∈ G.layer k ∧ i ∈ G.freshSites (t.erase i) := by
  obtain ⟨⟨c,l⟩,s⟩ := G.layer_mem.mp a
  have E := Finset.erase_subset i t
  refine ⟨G.layer_mem.mpr ⟨⟨E.trans c,by rw [Finset.card_erase_of_mem b,l];omega⟩,?_⟩,
    Finset.mem_sdiff.mpr ⟨c b,?_⟩⟩
  · exact fun x u y v => s x (E u) y (E v)
  intro h
  obtain ⟨x,hx,p⟩ := Finset.mem_biUnion.mp h
  exact s x (E hx) i b (Finset.mem_erase.mp hx).1 p

lemma insertion (k : ℕ) (f : Finset α → ℝ) :
    (k+1:ℝ)*(∑ t ∈ G.layer (k+1), f t) =
      ∑ t ∈ G.layer k, ∑ i ∈ G.freshSites t, f (insert i t) := by
  have E : (k+1:ℝ)*(∑ t ∈ G.layer (k+1), f t) =
      ∑ t ∈ G.layer (k+1), ∑ _i ∈ t, f t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t h => ?_
    rw [Finset.sum_const,nsmul_eq_mul,(G.layer_mem.mp h).1.2,Nat.cast_add,Nat.cast_one]
  rw [E,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,i⟩ h
    exact Finset.mem_sigma.mpr (G.delete (Finset.mem_sigma.mp h).1 (Finset.mem_sigma.mp h).2)
  · rintro ⟨t,i⟩ h
    exact Finset.mem_sigma.mpr ⟨G.extend (Finset.mem_sigma.mp h).1 (Finset.mem_sigma.mp h).2,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨t,i⟩ h
    exact congrArg (fun u : Finset α => (⟨u,i⟩ : Σ _ : Finset α, α))
      (Finset.insert_erase (Finset.mem_sigma.mp h).2)
  · rintro ⟨t,i⟩ h
    exact congrArg (fun u : Finset α => (⟨u,i⟩ : Σ _ : Finset α, α))
      (Finset.erase_insert (G.freshSites_fresh (Finset.mem_sigma.mp h).2))
  rintro ⟨t,i⟩ h
  exact congrArg f (Finset.insert_erase (Finset.mem_sigma.mp h).2).symm

end Mesh
end KiwiLean.S0003
