module

public import KiwiLean.R420.ConeFlat
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Linarith

public section

/-! # Propagation across strict half-spaces of a polytope

Only a local criterion for a linear maximum, an exposing functional for
each vertex, and affine spanning of neighboring star intersections will
be used. A small perturbation selects a unique maximum while preserving
every strict comparison of the original objective.
-/
namespace KiwiLean.R420
open Filter Topology
set_option autoImplicit false

variable {V : Type*}

structure PolyGraph (B : Submodule ℝ (V → ℝ)) (adj : V → V → Prop) : Prop where
  refl : ∀ v, adj v v
  symm : ∀ v w, adj v w → adj w v
  overlap : ∀ v w, adj v w → ∀ b ∈ B, (∀ u, adj v u → adj w u → b u = 0) → b = 0
  peak : ∀ v, ∃ b ∈ B, ∀ w, w ≠ v → b w < b v
  rise : ∀ b ∈ B, ∀ v w, b v < b w → ∃ u, adj v u ∧ b v < b u

namespace PolyGraph
variable {B : Submodule ℝ (V → ℝ)} {adj : V → V → Prop}
    (P : PolyGraph B adj) {b : V → ℝ} (hb : b ∈ B)
include P

theorem star (v : V) : ∀ a ∈ B, (∀ w, adj v w → a w = 0) → a = 0 :=
  fun _ ha h => P.overlap v v (P.refl v) _ ha fun w e _ => h w e

variable [Fintype V]
include hb

private theorem perturb (m : V) (mx : ∀ v, b v ≤ b m) :
    ∃ c ∈ B, (∀ v, v ≠ m → c v < c m) ∧ ∀ v w, c v < c w → b v ≤ b w := by
  obtain ⟨f,hf,peak⟩ := P.peak m
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v w, b v < b w → b v + t*f v < b w + t*f w := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases h : b v < b w
    · have a : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), b v + t*f v < b w + t*f w :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using h)
      exact (a.filter_mono nhdsWithin_le_nhds).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨t,gt,pt⟩ := (good.and self_mem_nhdsWithin).exists
  refine ⟨b + t • f,B.add_mem hb (B.smul_mem t hf),?_,?_⟩
  · intro v ne
    exact add_lt_add_of_le_of_lt (mx v) (mul_lt_mul_of_pos_left (peak v ne) pt)
  intro v w lt
  exact le_of_not_gt fun h => lt.not_ge (gt w v h).le

theorem positive {Y : Type*} (y : V → Y)
    (step : ∀ v w, 0 < b v → 0 < b w → adj v w → y v = y w)
    (v w : V) (hv : 0 < b v) (hw : 0 < b w) : y v = y w := by
  classical
  obtain ⟨m,_,mx⟩ := Finset.exists_max_image Finset.univ b ⟨v,Finset.mem_univ _⟩
  obtain ⟨c,hc,peak,mono⟩ := P.perturb hb m (fun u => mx _ (Finset.mem_univ u))
  have to_max (u : V) (hu : 0 < b u) : y u = y m := by
    let S := Finset.univ.filter fun i => 0 < b i ∧ y i = y u
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image S c
      ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,rfl⟩⟩
    obtain ⟨a,e⟩ := (Finset.mem_filter.mp hi).2
    by_cases eq : i = m
    · exact e.symm.trans (congrArg y eq)
    obtain ⟨j,ij,lt⟩ := P.rise _ hc i m (peak i eq)
    have pos := a.trans_le (mono _ _ lt)
    exact (lt.not_ge (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,
      (step i j a pos ij).symm.trans e⟩))).elim
  exact (to_max v hv).trans (to_max w hw).symm

#print axioms positive
end PolyGraph
end KiwiLean.R420
