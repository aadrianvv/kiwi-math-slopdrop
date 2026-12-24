import KiwiLean.P25b.Charts
import KiwiLean.P25b.Render

/-! R408 §§3–4. Carry one actual path and its unnormalized transfer
while following an interval. The local coordinate changes cancel at
all internal points. -/
noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α}
    {F E D V U W : Finset α} {e f : α → α}
    {a : Chart P E U} {b : Chart P D W} {c : Chart P F V}

namespace Chart
variable (a b c)

theorem real (m : Agree P.G Set.univ id e) :
    Agree P.G a.state.S id (a.along c e) := by
  intro T _
  obtain ⟨g,hg,w⟩ := m (T.image a.g.symm) (Set.subset_univ _)
  exact ⟨c.g*g*a.g⁻¹,P.G.mul_mem (P.G.mul_mem c.mem hg) (P.G.inv_mem a.mem),
    fun z hz => congrArg c.g (w _ (mem_image_of_mem a.g.symm hz))⟩

theorem fork_real (op : Joint P.G F V E U D W e f) : (a.fork b c op).Real :=
  ⟨a.real c op.moveLeft,b.real c op.moveRight⟩

theorem transit (laws : RowLaws P.G) (t : Transit P.G F E (Scope P.G E U) e) :
    Transit P.G c.state.F a.state.F a.state.S (a.along c e) := by
  rw [c.names,a.names,a.domain]
  exact t.rebase laws P.cl c.mem a.mem

end Chart

/-- A path product from an ancestor to a prescribed lower chart. -/
inductive Prefix (a : Chart P E U) : Products P → Prop
  | start : Prefix a 1
  | fromPath {F V : Finset α} {d : α → α} (c : Chart P F V)
      (act : Transit P.G F E (Scope P.G E U) d)
      (p : Arrow a.state c.state) (eq : p.f = a.along c d) : Prefix a p.code

namespace Prefix
variable {x : Products P}

theorem good (h : Prefix a x) (laws : RowLaws P.G) : GoodProduct P x := by
  cases h with
  | start => exact .inl rfl
  | fromPath c t p eq =>
    exact .inr ⟨_,_,p,by rw [eq]; exact a.transit c laws t,rfl⟩

theorem extend [Countable α] (h : Prefix c x) (laws : RowLaws P.G) (raw : Raw P.G F E e)
    (into : Set.MapsTo e (Scope P.G E U) (Scope P.G F V))
    (lift : Lifts (strong P.G E) (strong P.G F) (Scope P.G E U) e)
    (k : Arrow a.state c.state) (eq : k.f = a.along c e) (u : Gauges P) :
    Prefix (a.adjust u) (x * (k.code * action P u)) := by
  rw [← k.input]
  have atChild : (k.comp (a.state.rotate u)).f = (a.adjust u).along c e := by
    change k.f ∘ _ = _
    rw [eq]
    rfl
  cases h with
  | start =>
    rw [one_mul]
    exact .fromPath c ((Transit.refl Scope.stable).append laws P.cl P.ol Scope.stable
      into lift raw) _ atChild
  | @fromPath K Z d top act p ep =>
    rw [← p.code_comp]
    refine .fromPath top (act.append laws P.cl P.ol Scope.stable into lift raw) _ ?_
    change p.f ∘ (k.comp (a.state.rotate u)).f = _
    rw [ep,atChild]
    funext z
    change top.g (d (c.g.symm (c.g (e _)))) = _
    rw [c.g.symm_apply_apply]
    rfl

theorem descend [Countable α] (h : Prefix c x) (laws : RowLaws P.G)
    (raw : Raw P.G F D f) (op : Joint P.G F V E U D W id f) (u : Gauges P) :
    Prefix (a.adjust u) (x * ((a.fork b c op).l.code * action P u)) ∧
    Prefix (b.adjust u) (x * ((a.fork b c op).r.code * action P u)) :=
  ⟨h.extend laws (.inl rfl) op.left (op.liftLeft.relax (fun _ q => q.1)) _ rfl u,
    h.extend laws raw op.right (op.liftRight.relax (fun _ q => q.1)) _ rfl u⟩

end Prefix
#print axioms Prefix.descend
end KiwiLean.P25b
