import KiwiLean.P25b.Extensions
import KiwiLean.P25a.CutCriteria

/-! R408 §§2–3. Move tuples off a fresh cell in the residual of the
joint stabilizer. Countability then supplies one actual map whose image
misses the cell and which fixes chosen exterior data. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a KiwiLean.R418.CanonicalLayers
  KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {A X : Set α} {a : α} {D E V : Finset α}

/-- Local avoidance, also fixing any previously placed points. -/
def Avoids (H : GroupOn α) (X : Set α) :=
  ∀ V W : Finset α, (V : Set α) ⊆ X → ∃ g ∈ guard H V, Set.MapsTo g W X

theorem Avoids.embedding [Countable α] (h : Avoids H X) (sub : (V : Set α) ⊆ X) :
    ∃ e : α → α, Agree H Set.univ id e ∧ (∀ x, e x ∈ X) ∧ ∀ x ∈ V, e x = x := by
  classical
  let : Encodable α := Encodable.ofCountable _
  let Y := {U : Finset (α × α) // (∀ t ∈ U, t.2 ∈ X) ∧ ∃ g ∈ H, ∀ t ∈ U, g t.1 = t.2}
  let T (a : α) : Set Y := {U | ∃ b, (a,b) ∈ U.val}
  have large (a : α) : ∀ U : Y, ∃ B ∈ T a, U ≤ B := by
    intro U
    obtain ⟨g,hg,w⟩ := U.property.2
    obtain ⟨f,hf,move⟩ := h (U.val.image Prod.snd) {g a} (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact U.property.1 _ ht)
    let B : Y := ⟨insert (a,f (g a)) U.val,by
      constructor
      · intro t ht
        rcases mem_insert.mp ht with rfl|u
        · exact move (mem_singleton_self _)
        exact U.property.1 _ u
      refine ⟨f*g,H.mul_mem hf.1 hg,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|u
      · rfl
      exact (congrArg f (w _ u)).trans (hf.2 _ (mem_image_of_mem Prod.snd u))⟩
    exact ⟨B,⟨_,mem_insert_self ..⟩,subset_insert _ _⟩
  let C (a : α) : Order.Cofinal Y := ⟨T a,large a⟩
  let B : Y := ⟨V.image (fun x => (x,x)),by
    constructor
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact sub hx
    refine ⟨1,H.one_mem,?_⟩
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    rfl⟩
  let u := Order.sequenceOfCofinals B C
  have mono : Monotone u := Order.sequenceOfCofinals.monotone ..
  have all (x : α) : ∃ n b, (x,b) ∈ (u n).val :=
    ⟨_,Order.sequenceOfCofinals.encode_mem B C x⟩
  choose n e act using all
  refine ⟨e,?_,fun x => (u _).property.1 _ (act x),?_⟩
  · intro W _
    obtain ⟨k,le⟩ := Finite.exists_le (fun x : W => n x.val)
    obtain ⟨g,hg,w⟩ := (u k).property.2
    exact ⟨g,hg,fun x hx => w _ (mono (le ⟨x,hx⟩) (act x))⟩
  intro x hx
  obtain ⟨g,_,w⟩ := (u (n x)).property.2
  have here : (x,x) ∈ (u 0).val := mem_image_of_mem (fun z => (z,z)) hx
  exact (w _ (act x)).symm.trans (w _ (mono (Nat.zero_le _) here))

variable [Countable α]

/-- Every fresh marker can be reached from one avoiding a prescribed
finite tuple. A repeated residual colour among spare markers suffices. -/
theorem move_fresh (laws : RowLaws G) (row : Row G A) (cl : Closed G) (o : Oligo G Set.univ)
    (fresh : Fresh G A D a) (W : Finset α) :
    ∃ b, Fresh G A W b ∧ ∃ g ∈ strong G D, g b = a := by
  classical
  let B := {z | Fresh G A (D ∪ W) z} \ ({a} : Set α)
  let : Infinite B := ((laws.fresh row (D ∪ W)).sdiff (Set.finite_singleton a)).to_subtype
  let Q := orbit (strong G D) Set.univ Unit
  let : Finite (Quotient Q) := (strong_oligo cl o).finite _
  let color (z : B) := Quotient.mk Q (fun _ => ⟨z.val,Set.mem_univ _⟩)
  have pick : ¬Function.Injective color := fun inj =>
    (not_finite_iff_infinite.mpr (inferInstance : Infinite B)) (Finite.of_injective _ inj)
  unfold Function.Injective at pick
  push Not at pick
  obtain ⟨t,u,eq,ne⟩ := pick
  have ft : Fresh G A (D ∪ W) t.val := t.property.1
  have fu : Fresh G A (D ∪ W) u.val := u.property.1
  obtain ⟨f,hf,d⟩ := Quotient.exact eq
  have move : f t.val = u.val := d ()
  obtain ⟨g,fix,ga,_⟩ := laws.free row fu.1 fresh.1 (insert t.val D) (by
    intro y hy
    rcases mem_insert.mp hy with rfl|k
    · exact ⟨laws.internal row ft.1 (fun e => ne (Subtype.ext e)),
        laws.internal row ft.1 t.property.2⟩
    exact ⟨fu.2 y (mem_union_left _ k),fresh.2 y k⟩)
  have fg : g.val ∈ guard G D := ⟨g.property,fun z hz => fix z (mem_insert_of_mem hz)⟩
  refine ⟨t.val,ft.mono subset_union_right,_,strong_normal cl _ fg _ hf,?_⟩
  change g.val (f (g.val.symm t.val)) = a
  rw [show g.val.symm t.val = t.val from g.val.symm_apply_eq.mpr
    (fix _ (mem_insert_self ..)).symm,move,ga]

theorem off_cell (p : Frame G A E) (o : Oligo G Set.univ) (fresh : Fresh G A E a)
    (sub : E ⊆ D) (clear : Fresh G A D a) (W : Finset α) :
    ∃ g ∈ strong G D, Set.MapsTo g (↑W : Set α) (fibre G A a)ᶜ := by
  obtain ⟨b,fb,g,hg,ga⟩ := move_fresh p.laws p.row p.closed o clear W
  have h := residual_le (p.closed.fix _) hg
  let u : G := ⟨g,h.1⟩
  have m : u.val b ∈ A := ga.symm ▸ fresh.1
  refine ⟨g,hg,?_⟩
  intro x hx
  have out := (p.at_marker (g := u) (fun z hz => h.2 z (sub hz)) fb.1 m x).not.mpr (fb.2 x hx)
  change g x ∉ fibre G A (g b) at out
  rwa [ga] at out

theorem avoids_cell (p : Frame G A E) (o : Oligo G Set.univ) (ha : Fresh G A E a) :
    Avoids (strong G E) (fibre G A a)ᶜ := by
  classical
  intro V W sub
  have clear : Fresh G A (E ∪ V) a := ⟨ha.1,fun z hz =>
    (mem_union.mp hz).elim (ha.2 z) (fun h => sub h)⟩
  obtain ⟨g,hg,e⟩ := off_cell p o ha subset_union_left clear W
  have le : guard G (E ∪ V) ≤ guard G E :=
    fun _ h => ⟨h.1,fun z hz => h.2 z (mem_union_left _ hz)⟩
  exact ⟨g,⟨residual_mono (p.closed.fix _) le hg,
    fun z hz => (residual_le (p.closed.fix _) hg).2 z (mem_union_right _ hz)⟩,e⟩

#print axioms Avoids.embedding
#print axioms avoids_cell
end KiwiLean.P25b
