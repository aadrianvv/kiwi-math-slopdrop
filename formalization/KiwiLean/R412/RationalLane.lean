import KiwiLean.R412.RationalTemporary
import KiwiLean.R412.Binning
import KiwiLean.R412.CourseReorder

/-!
# R412: the executable ordered bins (including zero-length roads)

List the nonempty numerical keys, not every integer in a possibly
enormous rational interval. Reserve separate endpoints by the
designated boundary bits. No sorting of real numbers is used.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing
open Perturbation.Exact

structure Lane (X : Type*) where
  rows : List X
  key : X → ℕ

namespace Lane

variable {X E : Type*} [DecidableEq X] (L : Lane X)

def count := (L.rows.toFinset.image L.key).card

def slot (i : ℕ) :=
  if hi : i < L.count then (L.rows.toFinset.image L.key).sort[i]'(by
    rw [length_sort]; exact hi) else 0

def group (i : ℕ) := L.rows.dedup.filter (fun x => L.key x = L.slot i)

def order (visit : List X → List X) :=
  ((List.range L.count).map (fun i => visit (L.group i))).flatten

structure Models (C : Course X) : Prop where
  count : L.count = C.n
  group : ∀ i, (C.group i).Perm (L.group i)

lemma nodup (i : ℕ) : (L.group i).Nodup := (List.nodup_dedup _).filter _

theorem grouped {S : Finset X} {k : X → ℕ} (p : X → ℝ)
    (hs : L.rows.toFinset = S) (hk : L.key = k) : L.Models (Course.grouped S k p) := by
  subst S k
  refine ⟨rfl,fun i => ?_⟩
  have he : L.slot i = Course.rank L.rows.toFinset L.key i := rfl
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) (L.nodup _)).mpr
  intro x
  change x ∈ Course.members _ _ _ ↔ _
  rw [Course.mem_members]
  simp [group,he]

def ofDisplay (Z : Display X E) (l : List X) (U : ℚ) (e : E)
    (left right : X) (closed : Bool) : Lane X :=
  let rows := l.filter (Z.onEdge e)
  let index := fun x => ⌊Z.pos e x/(4*U)⌋₊
  let top := rows.toFinset.sup index + 2
  ⟨rows, fun x => if x = left then 0 else
    if closed = true ∧ x = right then top else index x + 1⟩

theorem ofDisplay_models {Z : Display X E} {Y : Temporary X E}
    (h : Z.Depicts Y) {l : List X} (hl : ∀ x, x ∈ l)
    (U : ℚ) (e : E) (left right : X) (closed : Bool) {S : Finset X}
    (hm : ∀ x, x ∈ S ↔ Y.onEdge e x) (P : Course.Ends S (Y.pos e))
    (hf : ∀ x, P.left x ↔ x = left)
    (ht : ∀ x, P.right x ↔ closed = true ∧ x = right) :
    (ofDisplay Z l U e left right closed).Models (P.course U) := by
  let rows := l.filter (Z.onEdge e)
  have he : rows.toFinset = S := by
    ext x
    simp [rows,hl,h.membership,hm]
  have hi : (fun x => ⌊Z.pos e x/(4*U)⌋₊) = Course.Ends.index (p := Y.pos e) (U:ℝ) := by
    funext x
    have hr : ((Z.pos e x/(4*U):ℚ):ℝ) = Y.pos e x / (4*(U:ℝ)) := by
      rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,h.position]
    rw [Course.Ends.index,← hr,← Int.floor_toNat,← Int.floor_toNat,Rat.floor_cast]
  apply grouped _ _ he
  funext x
  simp only [ofDisplay,Course.Ends.key,Course.Ends.top,hf,ht,← hi,
    show (l.filter (Z.onEdge e)).toFinset = S from he]


#print axioms ofDisplay_models
end Lane
end KiwiLean.R412.Routing
