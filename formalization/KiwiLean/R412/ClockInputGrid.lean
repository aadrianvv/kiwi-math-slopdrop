import KiwiLean.R412.ClockScaleBits
import Mathlib.Data.Fintype.Sum

/-!
# R412: the single grid for all adaptive levels

Take the denominator product over the finite input table, scale
threshold and LP coordinates. No product over tapes, paths, colors or
future states occurs in this bound.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact.Kit
open Adaptive

variable {X I : Type*} {M N m b d : ℕ} {Q : Kit X I M N m}

abbrev Locations (X : Type*) (N m : ℕ) :=
  Fin m ⊕ Fin (N+1) ⊕ (Fin (N+1) × X × X) ⊕ Unit

def packGrid (Q : Kit X I M N m) : Locations X N m → ℚ
  | .inl i => Q.values i
  | .inr (.inl h) => Q.s h
  | .inr (.inr (.inl (h,x,y))) => Q.profile h x y
  | .inr (.inr (.inr _)) => Q.θ

structure RawGrid (Q : Kit X I M N m) (d a : ℕ) : Prop where
  cover : ∀ x, x ∈ Q.vertices
  values : ∀ i, MeshRat d a (Q.values i)
  theta : MeshRat d a Q.θ
  scale : ∀ h ≤ N, MeshRat d a (Q.s h)
  profile : ∀ h ≤ N, ∀ x y, MeshRat d a (Q.profile h x y)

def denomBits (n M N m b : ℕ) := radixBits M b * (m + ((N+1) + ((N+1)*(n*n)+1)))

variable [Fintype X]

theorem InputBits.common_grid (H : Q.InputBits b) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^denomBits (Fintype.card X) M N m b ∧ Q.RawGrid d (radixBits M b) := by
  have he (i) (_ : i ∈ (univ : Finset (Locations X N m))) :
      Short (radixBits M b) (Q.packGrid i) := by
    rcases i with i|(h|(⟨h,x,y⟩|u))
    · exact (H.values i).mono radix_ge
    · exact (H.s h (Nat.le_of_lt_succ h.isLt)).mono radix_ge
    · exact (H.profile h (Nat.le_of_lt_succ h.isLt) x y).mono radix_ge
    exact H.theta_bits
  obtain ⟨d,hd,hb,hs⟩ := MeshRat.clear univ Q.packGrid he
  refine ⟨d,hd,?_,H.cover,fun i => hs (.inl i) (mem_univ _),
    hs (.inr (.inr (.inr ()))) (mem_univ _),
    fun h hh => hs (.inr (.inl ⟨h,Nat.lt_succ_of_le hh⟩)) (mem_univ _),
    fun h hh x y => hs (.inr (.inr (.inl (⟨h,Nat.lt_succ_of_le hh⟩,x,y)))) (mem_univ _)⟩
  simpa only [denomBits,card_univ,Locations,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit] using hb

omit [Fintype X] in
lemma cost_grid {y : Point m} (hy : ∀ i, MeshRat d b (y i)) (p : List (Fin m)) :
    MeshRat d (b+p.length) (cost y p) := by
  induction p with
  | nil => simpa [cost] using (MeshRat.zero : MeshRat d b 0)
  | cons i p ih =>
    rw [List.length_cons,← add_assoc]
    simpa only [cost,List.map_cons,List.sum_cons] using
      ((hy i).mono (Nat.le_add_right b p.length)).add ih

variable [DecidableEq X]

theorem RawGrid.path_grid (H : Q.RawGrid d b) (T : Tower X M) (h : ℕ) (t : Cell X M)
    (x y : X) : MeshRat d (b+Fintype.card X) (Q.path T h t x y) := by
  let c := Clock.ExactClock.centresWith T T.fastSeed h t T.fallback
  let L (u v : X) := Q.coor.base h u v ::
    (List.range h).map fun i => Q.coor.extra h i (c i) u v
  have he (u v : X) : Q.coor.base h u v ∈ L u v := List.mem_cons_self
  have hl := (Bellman.line_sound he (u := x) (y := Q.values)
    (Bellman.table_spec he H.cover Q.values y (Fintype.card X-1)).1).2
  exact (cost_grid H.values (Bellman.shortest L (Q.coor.base h) Q.values Q.vertices x y)).mono
    (Nat.add_le_add_left (hl.trans (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x⟩)).le) _)

#print axioms InputBits.common_grid
#print axioms RawGrid.path_grid
end KiwiLean.R412.Bump.Exact.Kit
