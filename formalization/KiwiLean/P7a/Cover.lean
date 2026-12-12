module

public import KiwiLean.P7a.CoverGraph
public import Mathlib.Algebra.Group.Fin.Basic

/-! The grid and cyclic covers for the linear and growing edge deficits. -/

@[expose] public section
namespace KiwiLean.P7a

open Finset Rectangles
open scoped Fin.NatCast

noncomputable section

namespace Rectangles

variable {a j d : ℕ} [NeZero j]

/-- Partition the part of size `a` into residue classes modulo `j`. -/
def block (a : ℕ) (u : Fin j) : Finset (Fin a) :=
  univ.filter fun x => (x.val : Fin j) = u

@[simp] theorem mem_block (x : Fin a) (u : Fin j) :
    x ∈ block a u ↔ (x.val : Fin j) = u := by simp [block]

theorem block_pos (h : j ≤ a) (u : Fin j) : 1 ≤ (block a u).card := by
  apply card_pos.mpr
  refine ⟨⟨u.val, lt_of_lt_of_le u.isLt h⟩, mem_block _ _ |>.mpr ?_⟩
  exact Fin.cast_val_eq_self u

theorem block_le (ha : a ≤ j*d) (u : Fin j) : (block a u).card ≤ d := by
  have hj := NeZero.pos j
  rw [← card_range d]
  apply card_le_card_of_injOn (fun x : Fin a => x.val / j)
  · intro x _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hj, mul_comm]
    exact lt_of_lt_of_le x.isLt ha
  · intro x hx y hy he
    have e := congrArg Fin.val (((mem_block x u).mp hx).trans ((mem_block y u).mp hy).symm)
    simp only [Fin.val_natCast] at e
    apply Fin.ext
    change x.val / j = y.val / j at he
    calc
      x.val = x.val % j + j * (x.val / j) := (Nat.mod_add_div _ _).symm
      _ = y.val := by rw [he, e, Nat.mod_add_div]

theorem sum_block (a j : ℕ) [NeZero j] : ∑ u : Fin j, (block a u).card = a := by
  unfold block
  rw [sum_card_fiberwise_eq_card_filter]
  simp

end Rectangles

/-- A grid of `j*k` rectangles, padded with extra vertices and with sides
enlarged to `d`. The two parts can have different sizes and group counts. -/
theorem attains_grid {a b j k r d : ℕ} {m : ℝ} (hj : 0 < j) (hk : 0 < k)
    (hr : j*k ≤ r) (ha : a ≤ j*d) (hb : b ≤ k*d)
    (hda : d ≤ a) (hdb : d ≤ b) (hd : 0 < d)
    (hm : m < (a:ℝ)*b + 2*r*d) :
    Attains (a+b+r) m (max (r:ℝ) d) := by
  let : NeZero j := ⟨hj.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  let R := (Fin j × Fin k) ⊕ Fin (r-j*k)
  let f : R → Fin j × Fin k := Sum.elim id fun _ => (0,0)
  apply enlarge (fun v => block a (f v).1) (fun v => block b (f v).2)
    (by simp [R, Nat.add_sub_of_le hr]) (fun _ => block_le ha _)
    (fun _ => block_le hb _) _ hda hdb hd hm
  intro x y
  exact ⟨Sum.inl (x.val, y.val), (mem_block _ _).mpr rfl, (mem_block _ _).mpr rfl⟩

/-- Retaining the exact partition gives multiplicity one on every old edge,
even when the number of rectangles exceeds the side lengths. -/
theorem attains_grid_exact {a b j k d : ℕ} {m : ℝ} (hj : 0 < j) (hk : 0 < k)
    (hja : j ≤ a) (hkb : k ≤ b) (ha : a ≤ j*d) (hb : b ≤ k*d)
    (hm : m < (a:ℝ)*b + k*a + j*b) :
    Attains (a+b+j*k) m (max (1:ℝ) d) := by
  let : NeZero j := ⟨hj.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  rw [← Nat.cast_one (R := ℝ)]
  apply attains (fun v : Fin j × Fin k => block a v.1) (fun v => block b v.2)
    (by simp) (fun _ => ⟨block_pos hja _, block_le ha _⟩)
    (fun _ => ⟨block_pos hkb _, block_le hb _⟩)
  · intro x y
    have he : (univ.filter fun v : Fin j × Fin k => x ∈ block a v.1 ∧ y ∈ block b v.2) =
        {((x.val : Fin j), (y.val : Fin k))} := by
      ext v
      simp [Prod.ext_iff, eq_comm]
    simp only [he, card_singleton, le_refl, and_self]
  · simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, ← mul_sum, sum_block, Nat.cast_mul]
    exact hm

/-- A union of `j` residue classes, possibly with repetitions. -/
private theorem classes_le {a r s j : ℕ} [NeZero r] (ha : a ≤ r*s)
    (f : Fin j → Fin r) :
    (univ.biUnion fun i => block a (f i)).card ≤ j*s := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin j, s := sum_le_sum fun _ _ => block_le ha _
    _ = _ := by simp

/-- Split the cyclic difference of two labels into a remainder and a multiple
of `j`. Repetitions are harmless since enlargement follows the cover. -/
theorem attains_cyclic {a b j r d s t : ℕ} {m : ℝ} (hj : 0 < j) (hr : 0 < r)
    (hrj : r ≤ j*j) (ha : a ≤ r*s) (hb : b ≤ r*t) (hs : j*s ≤ d) (ht : j*t ≤ d)
    (hda : d ≤ a) (hdb : d ≤ b) (hd : 0 < d)
    (hm : m < (a:ℝ)*b + 2*r*d) :
    Attains (a+b+r) m (max (r:ℝ) d) := by
  let : NeZero r := ⟨hr.ne'⟩
  let A (v : Fin r) := univ.biUnion fun i : Fin j => block a (v - (i.val : Fin r))
  let B (v : Fin r) := univ.biUnion fun i : Fin j => block b (v + ((j*i.val : ℕ) : Fin r))
  refine enlarge A B (Fintype.card_fin r) (fun v => (classes_le ha _).trans hs)
    (fun v => (classes_le hb _).trans ht) ?_ hda hdb hd hm
  intro x y
  let w : Fin r := (y.val : Fin r) - (x.val : Fin r)
  let i : Fin j := ⟨w.val % j, Nat.mod_lt _ hj⟩
  let l : Fin j := ⟨w.val / j, (Nat.div_lt_iff_lt_mul hj).mpr (w.isLt.trans_le hrj)⟩
  refine ⟨(x.val : Fin r) + (i.val : Fin r),
    mem_biUnion.mpr ⟨i, mem_univ _, (mem_block _ _).mpr ?_⟩,
    mem_biUnion.mpr ⟨l, mem_univ _, (mem_block _ _).mpr ?_⟩⟩
  · rw [add_sub_cancel_right]
  · have hw : i.val + j*l.val = w.val := Nat.mod_add_div _ _
    rw [add_assoc, ← Nat.cast_add, hw, Fin.cast_val_eq_self, add_comm, sub_add_cancel]

end
end KiwiLean.P7a
