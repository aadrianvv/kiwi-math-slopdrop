import KiwiLean.R412.RoutedLayout

/-!
# R412: reorder each bin without changing the route certificates

A bin may be visited in any order, including ties. Replacing the order
by the tour changes actual arc costs, but preserves bin membership,
jump coordinates, the no-missing-bin witness and the temporary
itineraries. The final distortion proof can use the new orders.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
variable {X E : Type*} {G : SimpleGraph X} {U T K : ℝ}

namespace Course

structure Reordered (C D : Course X) : Prop where
  count : D.n = C.n
  position : D.pos = C.pos
  groups : ∀ i, (C.group i).Perm (D.group i)

variable {C D : Course X}

theorem reorder (C : Course X)
    (h : ∀ i < C.n, ∃ l, (C.group i).Perm l ∧ variation G l ≤ K) :
    ∃ D : Course X, C.Reordered D ∧ ∀ i < D.n, variation G (D.group i) ≤ K := by
  have hh (i : ℕ) : ∃ l, (C.group i).Perm l ∧ (i < C.n → variation G l ≤ K) := by
    by_cases hi : i < C.n
    · obtain ⟨l,hl,hv⟩ := h i hi
      exact ⟨l,hl,fun _ => hv⟩
    exact ⟨C.group i,.refl _,fun hi' => (hi hi').elim⟩
  choose L he hv using hh
  have hf (i : ℕ) (hi : i < C.n) : L i ≠ [] :=
    fun hnil => C.filled i hi ((he i).trans (List.Perm.of_eq hnil)).eq_nil
  exact ⟨⟨C.n,L,hf,C.pos⟩,⟨rfl,rfl,he⟩,hv⟩

namespace Reordered
variable (h : C.Reordered D)

include h in
theorem order : C.order.Perm D.order := by
  unfold Course.order
  rw [h.count]
  induction List.range C.n with
  | nil => exact List.Perm.refl _
  | cons i l ih =>
    simp only [List.map_cons,List.flatten_cons]
    exact (h.groups i).append ih

include h in
theorem original {i : ℕ} {x : X} (hx : D.atGroup i x) : C.atGroup i x :=
  ⟨h.count ▸ hx.1,(h.groups i).mem_iff.mpr hx.2⟩

def binned (b : C.Binned U) : D.Binned U where
  bin := b.bin
  order i j x y hx hy hij := by
    rw [h.position]
    exact b.order i j x y (h.original hx) (h.original hy) hij
  width i x y hx hy := by
    rw [h.position]
    exact b.width i x y (h.original hx) (h.original hy)
  indices i j hi hj hj' := b.indices i j hi hj (h.count ▸ hj')
  grid i x hx hi hi' := by
    rw [h.position]
    exact b.grid i x (h.original hx) hi (h.count ▸ hi')

def traversal (t : C.Traversal U) : D.Traversal U where
  p := t.p
  steps := t.steps
  jump := t.jump
  start x hx := by rw [h.position]; exact t.start x (h.order.mem_iff.mpr hx)
  finish x hx := by rw [h.position]; exact t.finish x (h.order.mem_iff.mpr hx)
  hit i hi hstep h0 h1 := by
    obtain ⟨x,hx,hp⟩ := t.hit i hi hstep h0 h1
    exact ⟨x,h.order.mem_iff.mp hx,by rw [h.position,hp]⟩

include h in
theorem locality (t : C.Local G U T) : D.Local G U T := by
  intro x hx y hy hxy
  rw [h.position] at hxy
  exact t x (h.order.mem_iff.mpr hx) y (h.order.mem_iff.mpr hy) hxy

end Reordered
end Course

theorem Across.reorder {C D : E → Course X} (h : ∀ e, (C e).Reordered (D e))
    {x y : X} {m : ℕ} (p : Across C U x y m) : Across D U x y m := by
  induction p with
  | stay x => exact .stay x
  | segment e hx hy hj _ ih =>
    exact .segment e ((h e).order.mem_iff.mp hx) ((h e).order.mem_iff.mp hy)
      (by rw [(h e).position]; exact hj) ih

theorem assemble_orders (C : E → Course X)
    (b : ∀ e, (C e).Binned U) (t : ∀ e, (C e).Traversal U)
    (loc : ∀ e, (C e).Local G U T) (hn : ∀ e, (C e).order.Nodup)
    (h : ∀ e i, i < (C e).n → ∃ l, ((C e).group i).Perm l ∧ variation G l ≤ K) :
    ∃ D : E → Course X, (∀ e, (C e).Reordered (D e)) ∧ Nonempty (RoutingData G D U T K) := by
  choose D he hv using fun e => (C e).reorder (h e)
  exact ⟨D,he,⟨⟨fun e => (he e).binned (b e),fun e => (he e).traversal (t e),
    fun e => (he e).locality (loc e),hv,fun e => (hn e).perm (he e).order⟩⟩⟩

#print axioms Across.reorder
#print axioms assemble_orders
end KiwiLean.R412.Routing
