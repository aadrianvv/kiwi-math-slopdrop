import KiwiLean.P25b.Colours

/-! R408 §§3–4. The actual change-of-coordinates group acts on the
simultaneous arity palettes. All raw path products have a common
finite set of representatives for this right action. -/

noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Classical
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C : State P} {n : ℕ}

namespace State

def rotate (A : State P) (u : Gauges P) : Arrow A A where
  f := (u A).val
  into := unit_maps (u A).property
  lift := by
    intro V _ g hg _
    refine ⟨_,strong_normal P.cl _ (u A).property.1 _ hg,?_⟩
    intro z _
    change (u A).val (g ((u A).val.symm ((u A).val z))) = _
    rw [Equiv.symm_apply_apply]

end State

def turn (u : Gauges P) : Products P :=
  fun _ c => c.bind (fun z => (z.1.rotate u).paintMap z.2)

theorem turn_paint (u : Gauges P) (x : Fin n → A.S) :
    turn u n (paint A x) = paint A ((A.rotate u).map x) := rfl

def action (P : Base α) : Gauges P →* Products P where
  toFun := turn
  map_one' := by
    funext n c
    rcases painted c with rfl|⟨D,x,rfl⟩
    · rfl
    rw [turn_paint]
    rfl
  map_mul' := by
    intro u v
    funext n c
    rcases painted c with rfl|⟨D,x,rfl⟩
    · rfl
    rw [turn_paint]
    change _ = turn u n (turn v n (paint D x))
    rw [turn_paint,turn_paint]
    rfl

theorem action_paint (u : Gauges P) (x : Fin n → A.S) :
    action P u n (paint A x) = paint A ((A.rotate u).map x) := rfl

namespace Arrow
variable (a : Arrow A B)

theorem input (u : Gauges P) :
    (a.comp (A.rotate u)).code = a.code * action P u := by
  funext n c
  change _ = a.code n (action P u n c)
  rcases painted c with rfl|⟨D,x,rfl⟩
  · rfl
  rw [action_paint]
  by_cases eq : D = A
  · subst D
    rw [correct,correct]
    rfl
  rw [wrong _ eq,wrong _ eq]

theorem output (u : Gauges P) :
    ((B.rotate u).comp a).code = action P u * a.code := by
  funext n c
  change _ = action P u n (a.code n c)
  rcases painted c with rfl|⟨D,x,rfl⟩
  · rfl
  by_cases eq : D = A
  · subst D
    rw [correct,correct,action_paint]
    rfl
  rw [wrong _ eq,wrong _ eq]
  rfl

end Arrow

def GoodProduct (P : Base α) (x : Products P) : Prop :=
  x = 1 ∨ ∃ (A B : State P) (a : Arrow A B), Transit P.G B.F A.F A.S a.f ∧ x = a.code

theorem finite_selection {ι M V : Type*} [Finite ι] (f : V → ι) (m : V → M) :
    ∃ D : Finset M, ∀ v, ∃ w, f v = f w ∧ m w ∈ D := by
  choose r eq using (fun i : Set.range f => i.property)
  let : Fintype (Set.range f) := Fintype.ofFinite _
  exact ⟨univ.image (m ∘ r),fun v => ⟨r ⟨_,v,rfl⟩,(eq ⟨_,v,rfl⟩).symm,
    mem_image_of_mem (m ∘ r) (mem_univ _)⟩⟩

theorem bounded_products [Infinite α] [Countable α] (P : Base α) (laws : RowLaws P.G) :
    ∃ D : Finset (Products P), ∀ x, GoodProduct P x → ∃ u, x * action P u ∈ D := by
  let : Fintype (State P) := Fintype.ofFinite _
  have small (A B : State P) : ∃ K : Finset (Products P), ∀ a : Arrow A B,
      Transit P.G B.F A.F A.S a.f → ∃ u, a.code * action P u ∈ K := by
    obtain ⟨C,_,code,eq⟩ := path_finiteness laws P.cl P.ol B.F A.F A.S
    let V := {a : Arrow A B // Transit P.G B.F A.F A.S a.f}
    let f (z : V) := code ⟨z.val.f,z.property⟩
    obtain ⟨D,pick⟩ := finite_selection f (fun a => a.val.code)
    refine ⟨D,?_⟩
    intro a t
    obtain ⟨b,hb,mem⟩ := pick ⟨a,t⟩
    obtain ⟨g,hg,e⟩ := eq ⟨a.f,t⟩ ⟨b.val.f,b.property⟩ hb
    let u : Gauges P := Function.update 1 A ⟨g,hg⟩
    have same : (A.rotate u).f = (g : α → α) := by
      change ((u A).val : α → α) = _
      rw [show u A = ⟨g,hg⟩ from Function.update_self ..]
    refine ⟨u,?_⟩
    rw [← a.input,Arrow.code_eq _ b.val]
    · exact mem
    change Agree B.H A.S (a.f ∘ (A.rotate u).f) b.val.f
    rw [same]
    exact e
  choose D hd using small
  refine ⟨insert 1 (univ.biUnion (fun A => univ.biUnion (D A))),?_⟩
  rintro x (rfl|⟨A,B,a,t,rfl⟩)
  · exact ⟨1,by rw [map_one,mul_one]; exact mem_insert_self ..⟩
  obtain ⟨u,h⟩ := hd A B a t
  exact ⟨u,mem_insert_of_mem (mem_biUnion.mpr
    ⟨A,mem_univ _,mem_biUnion.mpr ⟨B,mem_univ _,h⟩⟩)⟩

#print axioms action
#print axioms bounded_products
end KiwiLean.P25b
