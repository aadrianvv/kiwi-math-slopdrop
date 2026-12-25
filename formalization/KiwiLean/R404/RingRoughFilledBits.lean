import KiwiLean.R404.RingRoughNetSnapshot
import KiwiLean.R404.RingWiredOracle
import KiwiLean.R404.Dec25CorridorWholePaint

/-! If neither original terminal touches a paint and distinct paints
are nonadjacent, no incidence bits are required. The formula can use
the same list at every mesh, even for empty clipped pieces. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
open scoped Classical

def bareFormula {ι α : Type*} (rim : ι → α) (test : α → α → Prop) :
    List ι → α → α → Prop
  | [], j, k => test j k
  | i :: is, j, k => bareFormula rim test is j k ∨
      bareFormula rim test is j (rim i) ∧ bareFormula rim test is k (rim i)

theorem bare_exact {ι α : Type*} (C : ι → Set Site) (B : α → Set Site)
    (label : ι → α) (inj : Function.Injective label) (W : Set Site)
    (con : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, Walk (C i) x y)
    (shoulder : ∀ i, B (label i) = shore (C i))
    (apart : Pairwise fun i j => Disjoint (C i) (shore (C j)))
    (chosen : List ι) (unique : chosen.Nodup) {j k : α} (ne : j ≠ k)
    (off : ∀ i ∈ chosen, Disjoint (C i) (B j ∪ B k))
    (skip : ∀ i ∈ chosen, j ≠ label i ∧ k ≠ label i) :
    across (filled C W chosen) (B j) (B k) ↔
      bareFormula label (fun a b => a ≠ b ∧ across W (B a) (B b)) chosen j k := by
  induction chosen generalizing j k with
  | nil => exact (and_iff_right ne).symm
  | cons i l ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    have top := skip i List.mem_cons_self
    have sep (a) (mem : a ∈ l) : Disjoint (C a) (B (label i)) := by
      rw [shoulder]
      exact apart (fun eq => miss (eq ▸ mem))
    have diff (a) (mem : a ∈ l) : i ≠ a := fun eq => miss (eq ▸ mem)
    have part (a) (mem : a ∈ l) := disjoint_union_right.mp (off a (List.mem_cons_of_mem _ mem))
    have rem (a) (mem : a ∈ l) := skip a (List.mem_cons_of_mem _ mem)
    have inject : ∀ a ∈ l, label i ≠ label a := by
      exact fun a m eq => diff a m (inj eq)
    rw [filled,wired_crossing (con i) (off i List.mem_cons_self),bareFormula,← shoulder]
    exact or_congr (ih nd ne (fun a m => off a (List.mem_cons_of_mem _ m)) rem)
      (and_congr (ih nd top.1 (fun a m => disjoint_union_right.mpr ⟨(part a m).1,sep a m⟩)
          (fun a m => ⟨(rem a m).1,inject a m⟩))
        (ih nd top.2 (fun a m => disjoint_union_right.mpr ⟨(part a m).2,sep a m⟩)
          (fun a m => ⟨(rem a m).2,inject a m⟩)))

#print axioms bare_exact
end KiwiLean.R404.Triangular.RimRead
