import KiwiLean.R418.DecorationGraphs
import KiwiLean.R418.IntrinsicPaletteActions
import KiwiLean.R418.PointwisePermutationClosure

/-! Patterns of real component occupancies. Tags are positive sizes
minus one. A stabilizer fixes the *entire* unnumbered size pattern,
permuting its finitely many sites by its actual component action. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β T : Type*} {G : Subgroup (Equiv.Perm α)}

noncomputable def piece (π : α→β) (s : Finset α) (c : β) : Finset α := by
  classical exact s.filter (fun x=>π x=c)

@[simp] theorem mem_piece {π : α→β} {s : Finset α} {c : β} {x : α} :
    x∈piece π s c ↔ x∈s ∧ π x=c := by classical exact mem_filter

noncomputable def shape (π : α→β) (s : Finset α) : DecorationGraph β ℕ := by
  classical exact ⟨(s.image π).image (fun c=>(c,(piece π s c).card-1))⟩

theorem mem_shape (π : α→β) (s : Finset α) (c : β) (k : ℕ) :
    (c,k)∈(shape π s).graph ↔ (piece π s c).card=k+1 := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have := card_pos.mpr (show (piece π s (π x)).Nonempty from ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩)
    omega
  · intro h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(piece π s c).card by omega)
    obtain ⟨hs,rfl⟩ := mem_piece.mp hx
    refine mem_image.mpr ⟨π x,mem_image_of_mem π hs,?_⟩
    simp [h]

theorem shape_functional (π : α→β) (s : Finset α) {c : β} {a b : ℕ}
    (ha : (c,a)∈(shape π s).graph) (hb : (c,b)∈(shape π s).graph) : a=b :=
  Nat.succ.inj (((mem_shape π s c a).mp ha).symm.trans ((mem_shape π s c b).mp hb))

theorem shape_weight (π : α→β) (s : Finset α) :
    (shape π s).wt (fun k=>k+1)=s.card := by
  classical
  unfold DecorationGraph.wt shape
  rw [sum_image (by intro a _ b _ he; exact congrArg Prod.fst he)]
  have row (c) (hc:c∈s.image π) : (piece π s c).card-1+1=(piece π s c).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact Nat.sub_add_cancel (card_pos.mpr ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩)
  exact (sum_congr rfl row).trans (card_eq_sum_card_fiberwise (s:=s) (t:=s.image π) (f:=π)
    (fun _ hx=>mem_image_of_mem π hx)).symm

def cells (π : α→β) (c : β) := {x |π x=c}

theorem cell_image (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (c : β) : g.val '' cells π c=cells π (ρ g c) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (commute g y).trans (congrArg (ρ g) hy)
  · intro hx
    refine ⟨g.val.symm x,?_,g.val.apply_symm_apply x⟩
    apply (ρ g).injective
    exact (commute g (g.val.symm x)).symm.trans ((congrArg π (g.val.apply_symm_apply x)).trans hx)

theorem piece_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (s : Finset α) (c : β) :
    (piece π s c).map g.val.toEmbedding=piece π (s.map g.val.toEmbedding) (ρ g c) := by
  ext x
  obtain ⟨y,rfl⟩ := g.val.surjective x
  have mem (a : Finset α) : g.val y∈a.map g.val.toEmbedding ↔ y∈a := Finset.mem_map' g.val.toEmbedding
  simp only [mem,mem_piece,commute,Equiv.apply_eq_iff_eq]

theorem shape_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (s : Finset α) : (shape π s).change (ρ g)=shape π (s.map g.val.toEmbedding) := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro c k
  rw [mem_shape,mem_shape,←piece_translate π ρ commute,card_map]

/-- True shape stabilizer, not merely an abstract subgroup of finite
permutations which may fail to lift on the occupied sites. -/
def stabilizerOf (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) : Subgroup G where
  carrier := {g | ∀c k,(c,k)∈r.graph ↔ (ρ g c,k)∈r.graph}
  one_mem' := by simp
  mul_mem' {g h} hg hh c k := by simpa only [map_mul,Equiv.Perm.mul_apply] using (hh c k).trans (hg (ρ h c) k)
  inv_mem' {g} hg c k := by simpa using (hg ((ρ g).symm c) k).symm

def sitePerm (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) (g : stabilizerOf ρ r) : Equiv.Perm r.graph :=
  ((ρ g.val).prodCongr (Equiv.refl ℕ)).subtypeEquiv (fun i=>g.property i.1 i.2)

def sites (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) : stabilizerOf ρ r→*Equiv.Perm r.graph where
  toFun := sitePerm ρ r
  map_one' := Equiv.ext (fun i=>Subtype.ext (Prod.ext (by simp [sitePerm]) rfl))
  map_mul' g h := Equiv.ext (fun i=>Subtype.ext (Prod.ext (by
    change ρ (g.val*h.val) i.val.1=ρ g.val (ρ h.val i.val.1)
    rw [map_mul,Equiv.Perm.mul_apply]) rfl))

abbrev C (π : α→β) {r : DecorationGraph β ℕ} (i : r.graph) := cells π i.val.1
abbrev m {r : DecorationGraph β ℕ} (i : r.graph) := i.val.2+1

noncomputable def raw (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    (i : r.graph) : LocalSets (C π i) (m i) :=
  ⟨⟨piece π s i.val.1,(mem_shape π s i.val.1 i.val.2).mp (by simpa only [hs] using i.property)⟩,fun _ hx=>(mem_piece.mp hx).2⟩

noncomputable def colours (G : Subgroup (Equiv.Perm α)) (π : α→β) {r : DecorationGraph β ℕ}
    (s : Finset α) (hs : shape π s=r) : (i : r.graph)→ExteriorSetPalette G (C π i) (m i) :=
  fun i=>Quotient.mk _ (raw π s hs i)

def twists (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (r : DecorationGraph β ℕ) : PaletteTransport (sites ρ r) (fun i=>ExteriorSetPalette G (C π i) (m i)) :=
  actualPaletteTransport (stabilizerOf ρ r).subtype (sites ρ r) (C π) m
    (fun g i=>cell_image π ρ commute g.val i.val.1) (fun _ _=>rfl)

def ordinary (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :
    PaletteTransport (sites ρ r) (fun i=>Fin (K (m i))) :=
  ordinaryPaletteTransport (sites ρ r) (fun i=>K (m i)) (fun _ _=>rfl)

#print axioms shape_translate
#print axioms shape_weight
end KiwiLean.R418.OccupiedSetPattern
