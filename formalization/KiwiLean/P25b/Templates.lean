import KiwiLean.P25b.Fork

/-! R408 §3. Compare two-node operations by simultaneous placement
of both inputs. A common representative restriction on the right
input suffices since the right lifts fix the whole left image. -/
noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Classical Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C : State P}
    {X Y : Set α} {p q p' q' : Equiv.Perm α} {a b : Fork A B C}

def Template (a : Fork A B C) (p q : Equiv.Perm α) (Y : Set α) :=
  ∀ U V : Finset α, (U : Set α) ⊆ A.S → (V : Set α) ⊆ B.S ∩ Y →
    ∃ h ∈ C.H, (∀ z ∈ U, h (a.l.f z) = p z) ∧ ∀ z ∈ V, h (a.r.f z) = q z

def Simple (a : Fork A B C) :=
  ∃ (p q : Equiv.Perm α) (Y : Set α) (N : Finset α), p ∈ P.G ∧ q ∈ P.G ∧
    Template a p q Y ∧ N.card ≤ 5 ∧ Stable (guard P.G N) Y ∧ Avoids B.H Y

theorem Template.rotate (t : Template a p q Y) {g : Equiv.Perm α} (hg : g ∈ C.H) :
    Template a (g*p) (g*q) Y := by
  intro U V u v
  obtain ⟨h,hh,l,r⟩ := t U V u v
  exact ⟨g*h,C.H.mul_mem hg hh,fun z hz => congrArg g (l z hz),fun z hz => congrArg g (r z hz)⟩

theorem Template.twist (t : Template a p q Y) {w : Bool → Gauges P}
    (l : ∀ z, p ((w true A).val z) = p' z) (r : ∀ z, q ((w false B).val z) = q' z)
    (dom : Set.MapsTo (w false B).val X Y) : Template (a.twist w) p' q' X := by
  intro U V u v
  obtain ⟨g,hg,s,d⟩ := t (U.image (w true A).val) (V.image (w false B).val)
    (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact unit_maps (w true A).property (u hy)) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact ⟨unit_maps (w false B).property (v hy).1,dom (v hy).2⟩)
  exact ⟨g,hg,fun z hz => (s _ (mem_image_of_mem _ hz)).trans (l z),
    fun z hz => (d _ (mem_image_of_mem _ hz)).trans (r z)⟩

theorem Template.total (t : Template a p q Y) (U V : Finset α)
    (u : (U : Set α) ⊆ A.S) (v : (V : Set α) ⊆ B.S)
    {g : Equiv.Perm α} (hg : g ∈ B.H) (move : Set.MapsTo g V Y) :
    ∃ h ∈ C.H, (∀ z ∈ U, h (a.l.f z) = p z) ∧ ∀ z ∈ V, h (a.r.f z) = q (g z) := by
  have inside : Set.MapsTo g V B.S := fun _ h => B.stable g hg _ (v h)
  obtain ⟨f,hf,w⟩ := a.right V v g hg inside
  obtain ⟨h,hh,l,r⟩ := t U (V.image g) u (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨inside hy,move hy⟩)
  exact ⟨h*f,C.H.mul_mem hh hf.1,fun z hz =>
    (congrArg h (hf.2 _ (Set.mem_image_of_mem _ (u hz)))).trans (l z hz),
    fun z hz => (congrArg h (w z hz)).trans (r _ (mem_image_of_mem _ hz))⟩

theorem Template.same (t : Template a p q Y) (s : Template b p q Y) (avoid : Avoids B.H Y) :
    a.code = b.code := by
  apply Fork.code_eq
  intro U V u v
  obtain ⟨g,hg,move⟩ := avoid ∅ V (by simp)
  obtain ⟨f,hf,l,r⟩ := t.total U V u v hg.1 move
  obtain ⟨h,hh,m,n⟩ := s.total U V u v hg.1 move
  exact ⟨h⁻¹*f,C.H.mul_mem (C.H.inv_mem hh) hf,fun z hz =>
    h.symm_apply_eq.mpr ((l z hz).trans (m z hz).symm),fun z hz =>
    h.symm_apply_eq.mpr ((r z hz).trans (n z hz).symm)⟩

theorem Template.compare (t : Template a p q Y) (s : Template b p' q' X)
    (avoid : Avoids B.H X) (lp : p⁻¹*p' ∈ units P.G A.F A.S)
    (rq : q⁻¹*q' ∈ units P.G B.F B.S) (eq : q '' Y = q' '' X) :
    ∃ w, Branch.change (action P) a.code w = b.code := by
  let l : Gauges P := Function.update 1 A ⟨_,lp⟩
  let r : Gauges P := Function.update 1 B ⟨_,rq⟩
  let w (i : Bool) := if i then l else r
  have left : (w true A).val = p⁻¹*p' :=
    congrArg Subtype.val (show l A = ⟨_,lp⟩ from Function.update_self ..)
  have right : (w false B).val = q⁻¹*q' :=
    congrArg Subtype.val (show r B = ⟨_,rq⟩ from Function.update_self ..)
  refine ⟨w,?_⟩
  rw [← Fork.input]
  apply Template.same _ s avoid
  apply t.twist
  · intro z
    rw [left]
    exact p.apply_symm_apply _
  · intro z
    rw [right]
    exact q.apply_symm_apply _
  intro z hz
  have hit : q' z ∈ q '' Y := eq.symm ▸ Set.mem_image_of_mem _ hz
  obtain ⟨u,hu,h⟩ := hit
  rw [right]
  exact (q.symm_apply_eq.mpr h.symm).symm ▸ hu

#print axioms Template.compare
end KiwiLean.P25b
