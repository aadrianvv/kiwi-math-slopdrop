import KiwiLean.P25b.TightCut

/-! R408 §3. An omitted cell stays on one side of any supported cut
whose names avoid it. Its own names can be chosen in the same part as
its marker for all unary tests over any finite set outside the cell. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a KiwiLean.R418.CanonicalLayers
  KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A X Y : Set α} {a : α} {D E : Finset α}

def Hole (G : GroupOn α) (Y : Set α) :=
  ∃ (K : Set α) (a : α), Row G K ∧ a ∈ K ∧ Y = fibre G K a

theorem Hole.translate (h : Hole G Y) (laws : RowLaws G) (g : G) : Hole G (g.val '' Y) := by
  obtain ⟨K,b,row,bk,rfl⟩ := h
  obtain ⟨S,sub,size⟩ := row.large.exists_subset_card_eq 4
  have act (z : α) := laws.transfer row (row.translate g) S size sub bk g
    (fun _ hz => Set.mem_image_of_mem _ (sub hz)) (Set.mem_image_of_mem _ bk) z
  refine ⟨g.val '' K,g.val b,row.translate g,Set.mem_image_of_mem _ bk,?_⟩
  ext z
  obtain ⟨t,rfl⟩ := g.val.surjective z
  rw [act]
  exact ⟨fun ⟨y,hy,eq⟩ => (g.val.injective eq) ▸ hy,fun hy => Set.mem_image_of_mem _ hy⟩

theorem Hole.names (h : Hole G Y) (laws : RowLaws G) (out : (D : Set α) ⊆ Yᶜ) :
    ∃ B : Finset α, B.card ≤ 5 ∧ Stable (guard G B) Y ∧
      ∀ T, Stable (guard G D) T → Y ⊆ T → (B : Set α) ⊆ T := by
  classical
  obtain ⟨K,b,row,bk,rfl⟩ := h
  obtain ⟨B,sub,size⟩ := (laws.fresh row D).exists_subset_card_eq 4
  have inK : (B : Set α) ⊆ K := fun _ hz => (sub hz).1
  refine ⟨insert b B,(card_insert_le ..).trans (by omega),laws.named row bk size inK,?_⟩
  intro T stable inside z hz
  have bt : b ∈ T := inside (row.self bk)
  rcases mem_insert.mp hz with rfl|u
  · exact bt
  obtain ⟨g,f,gb,_⟩ := laws.free row bk (inK u) D (fun y hy => ⟨out hy,(sub u).2 y hy⟩)
  rw [← gb]
  exact stable _ ⟨g.property,f⟩ _ bt

variable [Countable α]

omit [Countable α] in
private theorem extra (row : Row G A) (ha : a ∈ A) (laws : RowLaws G)
    (cl : Closed G) (out : (D : Set α) ⊆ (fibre G A a)ᶜ) :
    ∃ (B : Finset α) (_ : Frame G A B), D ⊆ B ∧ Fresh G A B a := by
  classical
  obtain ⟨S,sub,size⟩ := (row.large.sdiff (Set.finite_singleton a)).exists_subset_card_eq 4
  have inK : (S : Set α) ⊆ A := fun _ h => (sub h).1
  exact ⟨D ∪ S,⟨laws,row,cl,S,size,inK,subset_union_right⟩,subset_union_left,ha,
    fun z hz => (mem_union.mp hz).elim (fun k => out k)
      (fun k => laws.internal row (inK k) (sub k).2)⟩

theorem Hole.avoid (h : Hole G Y) (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (out : (D : Set α) ⊆ Yᶜ) (W : Finset α) :
    ∃ g ∈ strong G D, Set.MapsTo g W Yᶜ := by
  obtain ⟨K,b,row,bk,rfl⟩ := h
  obtain ⟨B,p,sub,fresh⟩ := extra row bk laws cl out
  obtain ⟨g,hg,v⟩ := off_cell p o fresh Subset.rfl fresh W
  have le : guard G B ≤ guard G D := fun _ h => ⟨h.1,fun z hz => h.2 z (sub hz)⟩
  exact ⟨g,residual_mono (cl.fix _) le hg,v⟩

private theorem contained (row : Row G A) (ha : a ∈ A) (laws : RowLaws G)
    (cl : Closed G) (o : Oligo G Set.univ) (out : (D : Set α) ⊆ (fibre G A a)ᶜ)
    (s : Stable (guard G D) X) (sup : Supported G X) (ax : a ∈ X) :
    fibre G A a ⊆ X := by
  classical
  obtain ⟨B,p,sub,fresh⟩ := extra row ha laws cl out
  have st : Stable (guard G B) X :=
    s.sub (fun _ h => ⟨h.1,fun z hz => h.2 z (sub hz)⟩)
  obtain ⟨b,hb,g,hg,ga⟩ := move_fresh laws row cl o fresh {a}
  have ba : a ≠ b := fun e => hb.2 a (mem_singleton_self _) (e ▸ row.self ha)
  have gr := residual_le (cl.fix _) hg
  have bx : b ∈ X := (st.iff gr b).mp (ga.symm ▸ ax)
  obtain ⟨f,hf,w,fix⟩ := sup.independent cl st (F := B) (fun _ hz _ => hz) {a} g⁻¹
    (Subgroup.inv_mem _ hg) (by simpa using ax) (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact (show g.symm a = b from g.symm_apply_eq.mpr ga.symm).symm ▸ bx)
  have fa : f a = b := (w a (mem_singleton_self _)).trans (g.symm_apply_eq.mpr ga.symm)
  have fB := residual_le (cl.fix _) hf
  let u : G := ⟨f,fB.1⟩
  intro y hy
  by_contra no
  have z := (p.at_marker (g := u) fB.2 ha (show u.val a ∈ A from fa.symm ▸ hb.1) y).mpr hy
  change f y ∈ fibre G A (f a) at z
  rw [fa,fix _ no] at z
  exact ba (laws.unique row hy z)

theorem Hole.side (h : Hole G Y) (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (out : (D : Set α) ⊆ Yᶜ) (s : Stable (guard G D) X) (sup : Supported G X) :
    Y ⊆ X ∨ Y ⊆ Xᶜ := by
  obtain ⟨K,b,row,bk,rfl⟩ := h
  by_cases bx : b ∈ X
  · exact .inl (contained row bk laws cl o out s sup bx)
  exact .inr (contained row bk laws cl o out s.compl (sup.compl cl o s) bx)

#print axioms Hole.names
#print axioms Hole.avoid
#print axioms Hole.side
end KiwiLean.P25b
