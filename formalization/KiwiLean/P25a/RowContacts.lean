import KiwiLean.P25a.Exponential
import KiwiLean.R418.FibreTransport

/-! R407 §5. The contact arguments of R418 only use joint indiscernibility
and singleton repair. Here they are proved with these two hypotheses in
place of stability and small tuple growth. Even uniqueness follows from
joint indiscernibility, by testing one contact away from a second site. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A B : Set α} {a b y : α}

structure RowLaws (G : GroupOn α) : Prop where
  repair : ∀ {A : Set α} {y : α}, Row G A → ¬SetIndiscernible G A {y} →
    ∃ a, y ∈ fibre G A a
  joint : ∀ {A : Set α} {D : Finset α}, Row G A →
    (∀ y ∈ D, SetIndiscernible G A {y}) → SetIndiscernible G A D

theorem RowLaws.contact_test (H : RowLaws G) (row : Row G A) (hy : y ∈ fibre G A a)
    (hb : b ∈ A) (ne : b ≠ a) (sub : B ⊆ A) (large : B.Infinite) :
    ∃ D : Finset α, (∀ t ∈ D, t ∈ B) ∧
      ∀ g : G, Fixes G D g → g.val y = y → g.val a ≠ b := by
  classical
  by_contra! no
  let T := A \ {a}
  let U := B \ {a}
  let _ : Infinite U := (large.sdiff (Set.finite_singleton _)).to_subtype
  let _ : Infinite T := (row.large.sdiff (Set.finite_singleton _)).to_subtype
  have rest : SetIndiscernible G T {y,a} := by
    apply H.joint ⟨row.large.sdiff (Set.finite_singleton _),row.ind.weaken Set.sdiff_subset⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hy.2.2
    · rw [mem_singleton.mp hz]
      exact (row.self hy.1).2.2
  have replace {n : ℕ} (p : Fin n ↪ A) : ∃ q : Fin n ↪ T,
      MatchOrbit G {y} (Subtype.val ∘ p) (Subtype.val ∘ q) := by
    let V := (univ.image (fun i => (p i).val)).erase a
    have inT (t : V) : t.val ∈ T := by
      obtain ⟨ta,mem⟩ := mem_erase.mp t.property
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      exact ⟨e ▸ (p i).property,ta⟩
    let i : V ↪ T := ⟨fun t => ⟨t.val,inT t⟩,
      fun _ _ e => Subtype.ext (congrArg (fun z : T => z.val) e)⟩
    let j : V ↪ U := (Fintype.equivFin V).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding U))
    let k : U ↪ T := ⟨fun t => ⟨t.val,sub t.property.1,t.property.2⟩,
      fun _ _ e => Subtype.ext (congrArg (fun z : T => z.val) e)⟩
    obtain ⟨f,hf,ff,mv⟩ := set_indisc_index rest i (j.trans k)
    let D := univ.image fun t : V => (j t).val
    have inB : ∀ t ∈ D, t ∈ B := by
      intro t ht
      obtain ⟨s,_,rfl⟩ := mem_image.mp ht
      exact (j s).property.1
    obtain ⟨g,fg,gy,ga⟩ := no D inB
    let u : G := g * (⟨f,hf⟩ : G)
    have hit (s : Fin n) : u.val (p s).val ∈ T := by
      change g.val (f (p s).val) ∈ T
      by_cases eq : (p s).val = a
      · rw [eq,ff _ (mem_insert_of_mem (mem_singleton_self _)),ga]
        exact ⟨hb,ne⟩
      · let t : V := ⟨(p s).val,mem_erase.mpr ⟨eq,mem_image_of_mem _ (mem_univ s)⟩⟩
        have mt : f (p s).val = (j t).val := mv t
        rw [mt,fg _ (mem_image_of_mem _ (mem_univ t))]
        exact (k (j t)).property
    let q : Fin n ↪ T := ⟨fun s => ⟨_,hit s⟩,fun s t h =>
      p.injective (Subtype.ext (u.val.injective (congrArg (fun z : T => z.val) h)))⟩
    refine ⟨q,u.val,u.property,?_,fun _ => rfl⟩
    intro z hz
    change g.val (f z) = z
    rw [mem_singleton.mp hz,ff _ (mem_insert_self _ _),gy]
  apply hy.2.1
  intro n p q
  obtain ⟨u,hu⟩ := replace p
  obtain ⟨v,hv⟩ := replace q
  exact hu.trans ((hy.2.2 n u v).trans hv.symm)

theorem RowLaws.unique (H : RowLaws G) (row : Row G A)
    (h : y ∈ fibre G A a) (k : y ∈ fibre G A b) : a = b := by
  classical
  by_contra ab
  obtain ⟨c,hc,off⟩ := row.large.exists_notMem_finset {a,b}
  simp only [mem_insert,mem_singleton,not_or] at off
  let T : Finset α := {a,b,c}
  obtain ⟨D,inD,test⟩ := H.contact_test row h hc off.1 Set.sdiff_subset
    (row.large.sdiff T.finite_toSet)
  have avoid {x : α} (hx : x ∈ T) : x ∉ D := fun hd => (inD x hd).2 hx
  have ind := set_indisc_outside_internal_names G (A \ {b}) {y} D k.2.2
    (fun z hz => ⟨(inD z hz).1,fun e => (inD z hz).2
      (show z ∈ T by rw [show z = b from e]; simp [T])⟩)
  obtain ⟨g,fg,ac,_⟩ := ind.swap (a := a) (b := c) ⟨⟨h.1,ab⟩,avoid (by simp [T])⟩
    ⟨⟨hc,off.2⟩,avoid (by simp [T])⟩
  exact test g (fun z hz => fg z (mem_union_right _ hz))
    (fg _ (mem_union_left _ (mem_singleton_self _))) ac

theorem RowLaws.free (H : RowLaws G) (row : Row G A) (ha : a ∈ A) (hb : b ∈ A) (D : Finset α)
    (avoid : ∀ y ∈ D, y ∉ fibre G A a ∧ y ∉ fibre G A b) :
    ∃ g : G, Fixes G D g ∧ g.val a = b ∧ g.val b = a := by
  classical
  have one (y : D) : ∃ c : α, c ≠ a ∧ c ≠ b ∧ SetIndiscernible G (A \ {c}) {y.val} := by
    by_cases ok : SetIndiscernible G A {y.val}
    · obtain ⟨c,_,off⟩ := row.large.exists_notMem_finset {a,b}
      simp only [mem_insert,mem_singleton,not_or] at off
      exact ⟨c,off.1,off.2,ok.weaken Set.sdiff_subset⟩
    · obtain ⟨c,hc⟩ := H.repair row ok
      exact ⟨c,fun e => (avoid _ y.property).1 (e ▸ hc),
        fun e => (avoid _ y.property).2 (e ▸ hc),hc.2.2⟩
  choose c ca cb good using one
  let B := A \ Set.range c
  let _ := (row.large.sdiff (Set.finite_range c)).to_subtype
  have ind : SetIndiscernible G B D := by
    apply H.joint ⟨row.large.sdiff (Set.finite_range c),row.ind.weaken Set.sdiff_subset⟩
    intro z hz
    exact (good ⟨z,hz⟩).weaken (fun _ hw => ⟨hw.1,fun e => hw.2 ⟨_,Eq.symm e⟩⟩)
  exact ind.swap ⟨ha,fun ⟨z,e⟩ => ca z e⟩ ⟨hb,fun ⟨z,e⟩ => cb z e⟩

theorem RowLaws.spare (H : RowLaws G) (row : Row G A) {W : Set α} (many : W.Nontrivial)
    {T : Set α} (inf : T.Infinite) : ∃ c ∈ W, (T \ fibre G A c).Infinite := by
  obtain ⟨x,hx,y,hy,ne⟩ := many
  by_contra! no
  apply inf
  apply ((no x hx).union (no y hy)).subset
  intro t ht
  by_cases u : t ∈ fibre G A x
  · exact Or.inr ⟨ht,fun v => ne (H.unique row u v)⟩
  · exact Or.inl ⟨ht,u⟩

theorem RowLaws.internal (H : RowLaws G) (row : Row G A) {t : α} (ht : t ∈ A)
    (ne : t ≠ a) : t ∉ fibre G A a := fun h => ne (H.unique row (row.self ht) h)

theorem RowLaws.finite_inter (H : RowLaws G) (left : Row G A) (right : Row G B)
    (ha : a ∈ A ∩ B) (hb : b ∈ A ∩ B) (ne : b ≠ a)
    (many : ((A ∩ B) \ {a,b}).Nontrivial) : (A ∩ fibre G B a).Finite := by
  classical
  by_contra inf
  have large : (A ∩ fibre G B a).Infinite := inf
  obtain ⟨c,⟨hc,off⟩,free⟩ := H.spare left many right.large
  have ca : c ≠ a := fun e => off (Or.inl e)
  have cb : c ≠ b := fun e => off (Or.inr e)
  obtain ⟨y,⟨⟨ya,yb⟩,out⟩,room⟩ := H.spare left
    (large.sdiff (Set.finite_singleton a)).nontrivial free
  have ya' : y ≠ a := out
  have yb' : y ≠ b := fun e => H.internal right hb.2 ne (e ▸ yb)
  let W := ((B \ fibre G A c) \ fibre G A y) \ ({a,b} : Set α)
  have sub : W ⊆ B := fun _ h => h.1.1.1
  obtain ⟨D,inW,test⟩ := H.contact_test right yb hb.2 ne sub
    (room.sdiff ((Set.finite_singleton _).insert _))
  have avoid : ∀ t ∈ insert a (insert b D), t ∉ fibre G A y ∧ t ∉ fibre G A c := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal left ha.1 ya'.symm,H.internal left ha.1 ca.symm⟩
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal left hb.1 yb'.symm,H.internal left hb.1 cb.symm⟩
    exact ⟨(inW t ht).1.2,(inW t ht).1.1.2⟩
  obtain ⟨g,fg,gy,_⟩ := H.free left ya hc.1 _ avoid
  have avoid' : ∀ t ∈ insert c D, t ∉ fibre G B a ∧ t ∉ fibre G B b := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal right hc.2 ca,H.internal right hc.2 cb⟩
    have mem := inW t ht
    exact ⟨H.internal right (sub mem) (fun e => mem.2 (Or.inl e)),
      H.internal right (sub mem) (fun e => mem.2 (Or.inr e))⟩
  obtain ⟨h,fh,ab,_⟩ := H.free right ha.2 hb.2 _ avoid'
  apply test (g⁻¹*h*g)
  · intro t ht
    change g.val.symm (h.val (g.val t)) = t
    have ft := fg t (mem_insert_of_mem (mem_insert_of_mem ht))
    rw [ft,fh _ (mem_insert_of_mem ht),g.val.symm_apply_eq]
    exact ft.symm
  · change g.val.symm (h.val (g.val y)) = y
    rw [gy,fh _ (mem_insert_self _ _),g.val.symm_apply_eq]
    exact gy.symm
  · change g.val.symm (h.val (g.val a)) = b
    rw [fg _ (mem_insert_self _ _),ab,g.val.symm_apply_eq]
    exact (fg _ (mem_insert_of_mem (mem_insert_self _ _))).symm

private theorem enough (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A)
    (a b : α) : (A \ {a,b}).Nontrivial := by
  classical
  have bound : ({a,b} : Finset α).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  have ge := card_le_card_sdiff_add_card (s := S) (t := {a,b})
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (S \ {a,b}).card by omega)
  have incl (t) (ht : t ∈ S \ {a,b}) : t ∈ A \ {a,b} := by
    obtain ⟨m,off⟩ := mem_sdiff.mp ht
    exact ⟨sub m,by simpa using off⟩
  exact ⟨x,incl _ hx,y,incl _ hy,ne⟩

private theorem four_le (H : RowLaws G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A ∩ B)
    (ha : a ∈ A ∩ B) : fibre G A a ⊆ fibre G B a := by
  classical
  intro y hy
  by_contra no
  have spare : ∃ c, ∀ b, b ≠ c → y ∉ fibre G B b := by
    by_cases ok : SetIndiscernible G B {y}
    · exact ⟨a,fun _ _ h => h.2.1 ok⟩
    obtain ⟨c,hc⟩ := H.repair right ok
    exact ⟨c,fun b ne h => ne (H.unique right h hc)⟩
  obtain ⟨c,safe⟩ := spare
  obtain ⟨b,⟨hb,off⟩⟩ := (enough S card sub a c).nonempty
  have ba : b ≠ a := fun e => off (Or.inl e)
  have bc : b ≠ c := fun e => off (Or.inr e)
  have fa := H.finite_inter left right ha hb ba (enough S card sub a b)
  have fb := H.finite_inter left right hb ha ba.symm (enough S card sub b a)
  obtain ⟨D,inD,test⟩ := H.contact_test left hy hb.1 ba Set.sdiff_subset
    (left.large.sdiff (fa.union fb))
  have avoid : ∀ t ∈ insert y D, t ∉ fibre G B a ∧ t ∉ fibre G B b := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨no,safe _ bc⟩
    obtain ⟨mem,out⟩ := inD _ ht
    exact ⟨fun h => out (Or.inl ⟨mem,h⟩),fun h => out (Or.inr ⟨mem,h⟩)⟩
  obtain ⟨g,fg,ab,_⟩ := H.free right ha.2 hb.2 _ avoid
  exact test g (fixes_of_subset G fg (subset_insert _ _)) (fg _ (mem_insert_self _ _)) ab

theorem RowLaws.four (H : RowLaws G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A ∩ B)
    (ha : a ∈ A ∩ B) : fibre G A a = fibre G B a :=
  Set.Subset.antisymm (four_le H left right S card sub ha)
    (four_le H right left S card (fun _ m => (sub m).symm) ha.symm)

private theorem fibre_translate {y : α} (h : y ∈ fibre G A a) (g : G) :
    g.val y ∈ fibre G (g.val '' A) (g.val a) := by
  refine ⟨Set.mem_image_of_mem _ h.1,fun ok => h.2.1 ?_,?_⟩
  · have e : (g⁻¹).val '' (g.val '' A) = A := by
      rw [Set.image_image]
      simp
    have inv (z : α) : (g⁻¹).val (g.val z) = z := g.val.symm_apply_apply _
    simpa only [e,map_singleton,Equiv.toEmbedding_apply,inv] using ok.translate g⁻¹
  · have e : g.val '' (A \ {a}) = (g.val '' A) \ {g.val a} := by
      rw [Set.image_sdiff g.val.injective,Set.image_singleton]
    simpa only [e,map_singleton,Equiv.toEmbedding_apply] using h.2.2.translate g

theorem RowLaws.transfer (H : RowLaws G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A) (ha : a ∈ A)
    (g : G) (inside : ∀ t ∈ S, g.val t ∈ B) (ga : g.val a ∈ B) (y : α) :
    g.val y ∈ fibre G B (g.val a) ↔ y ∈ fibre G A a := by
  have shared : ((S.map g.val.toEmbedding : Finset α) : Set α) ⊆ (g.val '' A) ∩ B := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    exact ⟨Set.mem_image_of_mem _ (sub hx),inside _ hx⟩
  rw [← H.four (left.translate g) right _ (by rw [card_map,card]) shared
    ⟨Set.mem_image_of_mem _ ha,ga⟩]
  refine ⟨fun h => ?_,fun h => fibre_translate h g⟩
  have e : (g⁻¹).val '' (g.val '' A) = A := by
    rw [Set.image_image]
    simp
  have inv (z : α) : (g⁻¹).val (g.val z) = z := g.val.symm_apply_apply _
  simpa only [e,inv] using fibre_translate h g⁻¹

theorem RowLaws.move (H : RowLaws G) (row : Row G A)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A) (ha : a ∈ A)
    (g : G) (fix : Fixes G S g) (ga : g.val a ∈ A) (y : α) :
    g.val y ∈ fibre G A (g.val a) ↔ y ∈ fibre G A a :=
  H.transfer row row S card sub ha g (fun t ht => by rw [fix _ ht]; exact sub ht) ga y

#print axioms RowLaws.transfer
#print axioms RowLaws.unique
end KiwiLean.P25a
