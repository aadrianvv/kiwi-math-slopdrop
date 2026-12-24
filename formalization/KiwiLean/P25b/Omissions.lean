import KiwiLean.P25b.Holes

/-! R408 §3. Track pairwise disjoint omissions by finite names.
For each pair one set can be named off the other. This suffices
for moving a tuple off the whole family in the joint residual. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {O P : Finset (Set α)} {X Y : Set α}
    {D E : Finset α}

def ClearOf (O : Finset (Set α)) := {z | ∀ X ∈ O, z ∉ X}

def NamedOff (G : GroupOn α) (X Y : Set α) :=
  ∃ D : Finset α, Stable (guard G D) X ∧ (D : Set α) ⊆ Yᶜ

theorem NamedOff.symm (h : NamedOff G X Y) (hole : Hole G Y) (laws : RowLaws G)
    (dis : Disjoint X Y) : NamedOff G Y X := by
  classical
  obtain ⟨D,s,out⟩ := h
  obtain ⟨B,_,sb,inside⟩ := hole.names laws out
  exact ⟨B,sb,inside _ s.compl (fun _ hz hx => Set.disjoint_left.mp dis hx hz)⟩

theorem NamedOff.move (h : NamedOff G X Y) (g : G) :
    NamedOff G (g.val '' X) (g.val '' Y) := by
  classical
  obtain ⟨D,s,out⟩ := h
  refine ⟨g.val • D,s.conj g.property,?_⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp ht
  rintro ⟨y,hy,eq⟩
  exact out hz ((g.val.injective eq) ▸ hy)

structure Pack (G : GroupOn α) (O : Finset (Set α)) : Prop where
  holes : ∀ X ∈ O, Hole G X
  dis : ∀ X ∈ O, ∀ Y ∈ O, X ≠ Y → Disjoint X Y
  names : ∀ X ∈ O, ∀ Y ∈ O, X ≠ Y → NamedOff G X Y

namespace Pack

theorem empty (G : GroupOn α) : Pack G ∅ := by constructor <;> simp

variable (p : Pack G O)
include p

theorem mono (sub : P ⊆ O) : Pack G P :=
  ⟨fun _ h => p.holes _ (sub h),fun _ h _ k => p.dis _ (sub h) _ (sub k),
    fun _ h _ k => p.names _ (sub h) _ (sub k)⟩

theorem move (laws : RowLaws G) (g : G) : Pack G (O.image (fun X => g.val '' X)) := by
  constructor
  · intro X h
    obtain ⟨Y,k,rfl⟩ := mem_image.mp h
    exact (p.holes _ k).translate laws g
  · intro X h Y k ne
    obtain ⟨S,u,rfl⟩ := mem_image.mp h
    obtain ⟨T,v,rfl⟩ := mem_image.mp k
    apply Set.disjoint_left.mpr
    rintro z ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact Set.disjoint_left.mp (p.dis S u T v (fun e => ne (by rw [e]))) ha
      (g.val.injective eq ▸ hb)
  intro X h Y k ne
  obtain ⟨S,u,rfl⟩ := mem_image.mp h
  obtain ⟨T,v,rfl⟩ := mem_image.mp k
  exact (p.names S u T v (fun e => ne (by rw [e]))).move g

theorem add (laws : RowLaws G) (h : Hole G X) (s : Stable (guard G D) X)
    (out : (D : Set α) ⊆ ClearOf O) (sep : ∀ Y ∈ O, Y ⊆ Xᶜ) : Pack G (insert X O) := by
  classical
  have dis (Y) (hy : Y ∈ O) : Disjoint X Y := Set.disjoint_left.mpr (fun _ x y => sep Y hy y x)
  have names (Y) (hy : Y ∈ O) : NamedOff G X Y := ⟨D,s,fun _ hz => out hz Y hy⟩
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|u
    · exact h
    exact p.holes _ u
  · intro Y hy Z hz ne
    rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
    · contradiction
    · exact dis _ v
    · exact (dis _ u).symm
    exact p.dis _ u _ v ne
  intro Y hy Z hz ne
  rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
  · contradiction
  · exact names _ v
  · exact (names _ u).symm (p.holes _ u) laws (dis _ u)
  exact p.names _ u _ v ne

theorem avoid [Countable α] (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (out : (D : Set α) ⊆ ClearOf O) (W : Finset α) :
    ∃ g ∈ strong G D, Set.MapsTo g W (ClearOf O) := by
  classical
  induction O using Finset.induction_on with
  | empty => exact ⟨1,Subgroup.one_mem _,by simp [Set.MapsTo,ClearOf]⟩
  | @insert X O nx ih =>
    have sub : O ⊆ insert X O := subset_insert ..
    have out' : (D : Set α) ⊆ ClearOf O := fun _ hz Y hy => out hz Y (sub hy)
    obtain ⟨g,hg,move⟩ := ih (p.mono sub) out'
    have names (Y : O) := p.names Y.val (sub Y.property) X (mem_insert_self ..)
      (fun e => nx (e ▸ Y.property))
    choose B stable avoid using (show ∀ Y : O,
      ∃ U : Finset α, Stable (guard G U) Y.val ∧ (U : Set α) ⊆ Xᶜ from names)
    let T := D ∪ univ.biUnion B
    have clear : (T : Set α) ⊆ Xᶜ := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact out h X (mem_insert_self ..)
      obtain ⟨Y,_,k⟩ := mem_biUnion.mp h
      exact avoid Y k
    obtain ⟨f,hf,off⟩ := (p.holes X (mem_insert_self ..)).avoid laws cl o clear (W.image g)
    have le : guard G T ≤ guard G D :=
      fun _ h => ⟨h.1,fun t ht => h.2 t (mem_union_left _ ht)⟩
    refine ⟨f*g,Subgroup.mul_mem _ (residual_mono (cl.fix _) le hf) hg,?_⟩
    intro z hz Y hy
    rcases mem_insert.mp hy with rfl|k
    · exact off (mem_image_of_mem g hz)
    have h := residual_le (cl.fix _) hf
    let i : O := ⟨Y,k⟩
    apply (stable i).compl f _ _ (move hz Y k)
    exact ⟨h.1,fun t ht => h.2 t (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩))⟩

/-- At most one omission can be charged to each top name. -/
theorem card (meet : ∀ Y ∈ O, ∃ z ∈ D, z ∈ Y) : O.card ≤ D.card := by
  choose z hz hit using (fun Y : O => meet Y.val Y.property)
  let f (Y : O) : D := ⟨z Y,hz Y⟩
  have inj : Function.Injective f := by
    intro X Y eq
    by_contra ne
    have dis := p.dis _ X.property _ Y.property (fun e => ne (Subtype.ext e))
    have e : z X = z Y := congrArg Subtype.val eq
    exact Set.disjoint_left.mp dis (hit X) (e.symm ▸ hit Y)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end Pack
#print axioms Pack.avoid
#print axioms Pack.card
end KiwiLean.P25b
