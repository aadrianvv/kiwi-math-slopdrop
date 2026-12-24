import KiwiLean.R418.OccupiedSetPattern
import KiwiLean.R418.ActualOrbitExtension

/-! Reconstruction and numerical untwisting over a genuine fixed
component-size pattern. Density of the closed quotient is used only
on the finite list of sites of an ordinary decoration. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β : Type*} {G : Subgroup (Equiv.Perm α)}

theorem fixes_shape (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    {r : DecorationGraph β ℕ} (g : stabilizerOf ρ r) {s : Finset α} (hs : shape π s=r) :
    shape π (s.map g.val.val.toEmbedding)=r := by
  rw [←shape_translate π ρ commute,hs]
  exact (DecorationGraph.change_ext _ _ _).mpr g.property

theorem colours_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    {r : DecorationGraph β ℕ} (g : stabilizerOf ρ r) (s : Finset α) (hs : shape π s=r) :
    (twists π ρ commute r).translate g (colours G π s hs) =
      colours G π (s.map g.val.val.toEmbedding) (fixes_shape π ρ commute g hs) := by
  funext j
  obtain ⟨i,ei⟩ := (sites ρ r g).surjective j
  subst j
  rw [PaletteTransport.translate_at _ _ _ i _ rfl]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply Subtype.ext
  exact piece_translate π ρ commute g.val s i.val.1

theorem exists_site (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    {x : α} (hx : x∈s) : ∃i : r.graph,x∈(raw π s hs i).val.val := by
  classical
  have pos : 0<(piece π s (π x)).card := card_pos.mpr ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩
  let k := (piece π s (π x)).card-1
  have tag : (π x,k)∈r.graph := hs ▸ (mem_shape π s (π x) k).mpr (by dsimp only [k]; omega)
  exact ⟨⟨(π x,k),tag⟩,mem_piece.mpr ⟨hx,rfl⟩⟩

theorem site_disjoint (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    (i j : r.graph) (ij : i≠j) : Disjoint (C π i) (C π j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply ij
  have c : i.val.1=j.val.1 := hi.symm.trans hj
  have t : (i.val.1,j.val.2)∈(shape π s).graph := by rw [hs,c]; exact j.property
  exact Subtype.ext (Prod.ext c (shape_functional π s (hs ▸ i.property) t))

/-- If all true local types match, alignment can be lifted by successively
fixing the other finite pieces. The conclusion is a real ambient
automorphism, not an automorphism of the finite induced substructure. -/
theorem match_colours (π : α→β) {r : DecorationGraph β ℕ} (s t : Finset α) (hs : shape π s=r) (ht : shape π t=r)
    (eq : colours G π s hs=colours G π t ht) : ∃g : G,s.map g.val.toEmbedding=t := by
  classical
  let u (i : r.graph) := (raw π s hs i).val.val
  let v (i : r.graph) := (raw π t ht i).val.val
  have e (i : r.graph) : ExteriorSetTypeEq G (C π i) (u i) (v i) := Quotient.exact (congrFun eq i)
  obtain ⟨g,hg,moves⟩ := assemble_set_types G (C π) (site_disjoint π s hs) u v
    (fun i=>(raw π s hs i).property) (fun i=>(raw π t ht i).property) e
  refine ⟨⟨g,hg⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨i,inside⟩ := exists_site π s hs hy
    exact (mem_piece.mp ((moves i _).mp ⟨y,inside,rfl⟩)).1
  · intro hx
    obtain ⟨i,inside⟩ := exists_site π t ht hx
    obtain ⟨y,hy,hit⟩ := (moves i _).mpr inside
    exact mem_map.mpr ⟨y,(mem_piece.mp hy).1,hit⟩

/-- All sizes are measured with their true total source weight. -/
abbrev Tag (K : ℕ→ℕ) := (j : ℕ) × Fin (K (j+1))

noncomputable def paint {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i))) :
    DecorationGraph β (Tag K) := by
  classical exact ⟨univ.image (fun i : r.graph=>(i.val.1,⟨i.val.2,u i⟩))⟩

theorem mem_paint {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i)))
    (c : β) (j : ℕ) (k : Fin (K (j+1))) :
    (c,⟨j,k⟩)∈(paint r u).graph ↔ ∃h : (c,j)∈r.graph,u ⟨(c,j),h⟩=k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨d,l⟩,hi⟩,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    obtain rfl : l=j := congrArg Sigma.fst he
    exact ⟨hi,sigma_mk_injective (β:=fun j=>Fin (K (j+1))) (i:=l) he⟩
  · rintro ⟨h,rfl⟩
    exact mem_image_of_mem _ (mem_univ (⟨(c,j),h⟩ : r.graph))

theorem paint_wt {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i))) :
    (paint r u).wt (fun t=>t.1+1)=r.wt (fun j=>j+1) := by
  classical
  unfold DecorationGraph.wt paint
  rw [sum_image (by
    intro i _ j _ he
    exact Subtype.ext (Prod.ext (congrArg (fun p : β×Tag K=>p.1) he) (congrArg (fun p : β×Tag K=>p.2.1) he)))]
  exact sum_coe_sort (s:=r.graph) (f:=fun i=>i.2+1)

/-- Any actual transport between the two painted graphs first matches
their entire size patterns; within a fixed pattern it is thus in the
true size-preserving setwise stabilizer, with its ordinary colour values
unchanged at every site. -/
theorem paint_shape_move {K : ℕ→ℕ} {a b : DecorationGraph β ℕ}
    (u : ∀i : a.graph,Fin (K (m i))) (v : ∀j : b.graph,Fin (K (m j))) (e : Equiv.Perm β)
    (eq : (paint a u).change e=paint b v) :
    a.change e=b := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro c j
  have good := (DecorationGraph.change_ext _ _ _).mp eq
  constructor
  · intro h
    let k := u ⟨(c,j),h⟩
    exact ((mem_paint b v (e c) j k).mp ((good c ⟨j,k⟩).mp ((mem_paint a u c j k).mpr ⟨h,rfl⟩))).choose
  · intro h
    let k := v ⟨(e c,j),h⟩
    exact ((mem_paint a u c j k).mp ((good c ⟨j,k⟩).mpr ((mem_paint b v (e c) j k).mpr ⟨h,rfl⟩))).choose

theorem paint_lift (ρ : G→*Equiv.Perm β) {K : ℕ→ℕ} {a b : DecorationGraph β ℕ}
    (u : ∀i : a.graph,Fin (K (m i))) (v : ∀j : b.graph,Fin (K (m j))) {e : Equiv.Perm β}
    (close : e∈finiteAgreementClosure ρ.range) (eq : (paint a u).change e=paint b v) :
    ∃g : G,(paint a u).change (ρ g)=paint b v := by
  classical
  let S := (paint a u).graph.image Prod.fst
  obtain ⟨h,⟨g,rfl⟩,agree⟩ := close S
  refine ⟨g,?_⟩
  rw [←eq]
  apply DecorationGraph.ext
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨a,ha,(congrArg (fun z=>(z,a.2)) (agree a.1 (mem_image_of_mem Prod.fst ha)).symm).trans he⟩
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨a,ha,(congrArg (fun z=>(z,a.2)) (agree a.1 (mem_image_of_mem Prod.fst ha))).trans he⟩

theorem same_paint (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) (K : ℕ→ℕ)
    (u v : ∀i : r.graph,Fin (K (m i))) {g : G} (eq : (paint r u).change (ρ g)=paint r v) :
    ∃ f : stabilizerOf ρ r,(ordinary ρ K r).translate f u=v := by
  have valid := (DecorationGraph.change_ext _ _ _).mp (paint_shape_move u v _ eq)
  let f : stabilizerOf ρ r := ⟨g,valid⟩
  refine ⟨f,funext (fun j=>?_)⟩
  obtain ⟨i,ei⟩ := (sites ρ r f).surjective j
  subst j
  rw [PaletteTransport.translate_at _ _ _ i _ rfl]
  have hit := (DecorationGraph.change_ext _ _ _).mp eq i.val.1 (⟨i.val.2,u i⟩ : Tag K)
  obtain ⟨hv,he⟩ := (mem_paint _ _ _ _ _).mp (hit.mp ((mem_paint _ _ _ _ _).mpr ⟨i.property,rfl⟩))
  exact Fin.ext ((congrArg Fin.val he).symm)

#print axioms match_colours
#print axioms paint_lift
end KiwiLean.R418.OccupiedSetPattern
