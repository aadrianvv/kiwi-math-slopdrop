import KiwiLean.P25a.FreshTransport

/-! R407 §7. Compare arbitrary tuples in the exterior of a common fresh
marker. The relation is independent of that marker, and invariant under
the guard stabilizer even when the row itself is moved. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α ι : Type*} {G : GroupOn α} {A : Set α} {E : Finset α}
    {a b : α} {x y u v : ι → α}

structure Frame (G : GroupOn α) (A : Set α) (E : Finset α) where
  laws : RowLaws G
  row : Row G A
  closed : Closed G
  pads : Finset α
  size : pads.card = 4
  subset : (↑pads : Set α) ⊆ A
  kept : pads ⊆ E

def Clear (G : GroupOn α) (A : Set α) (E : Finset α) (x : ι → α) (a : α) : Prop :=
  Fresh G A E a ∧ ∀ i, x i ∉ fibre G A a

abbrev exteriorGroup (G : GroupOn α) (A : Set α) (E : Finset α) (a : α) :=
  residual (support (guard G E) (fibre G A a)ᶜ)

def Nearby (G : GroupOn α) (A : Set α) (E : Finset α) (x y : ι → α) : Prop :=
  ∃ a, Clear G A E x a ∧ Clear G A E y a ∧ MatchOrbit (exteriorGroup G A E a) ∅ x y

namespace Frame
variable (p : Frame G A E)
include p

theorem at_marker {g : G} (fg : Fixes G E g) (ha : a ∈ A) (ga : g.val a ∈ A) (z : α) :
    g.val z ∈ fibre G A (g.val a) ↔ z ∈ fibre G A a :=
  p.laws.move p.row p.pads p.size p.subset ha g (fun t ht => fg t (p.kept ht)) ga z

theorem conjugate {g : G} (fg : Fixes G E g) (ha : a ∈ A) (ga : g.val a ∈ A)
    {f : Equiv.Perm α} (hf : f ∈ exteriorGroup G A E a) :
    g.val * f * g.val⁻¹ ∈ exteriorGroup G A E (g.val a) := by
  apply residual_conj ((p.closed.fix _).fix _) g.val _ hf
  intro r hr
  refine ⟨⟨G.mul_mem (G.mul_mem g.property hr.1.1) (G.inv_mem g.property),?_⟩,?_⟩
  · intro z hz
    have e : g.val⁻¹ z = z := g.val.symm_apply_eq.mpr (fg z hz).symm
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e,hr.1.2 z hz,fg z hz]
  · intro z hz
    have mem : g.val⁻¹ z ∈ fibre G A a := by
      apply (p.at_marker fg ha ga _).mp
      simpa using (not_not.mp (show ¬z ∉ fibre G A (g.val a) from hz))
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hr.2 _ (not_not.mpr mem)]
    simp

theorem carry {g : G} (fg : Fixes G E g) (ha : a ∈ A) (ga : g.val a ∈ A)
    (gx : ∀ i, g.val (x i) = u i) (gy : ∀ i, g.val (y i) = v i)
    (m : MatchOrbit (exteriorGroup G A E a) ∅ x y) :
    MatchOrbit (exteriorGroup G A E (g.val a)) ∅ u v := by
  obtain ⟨f,hf,_,d⟩ := m
  refine ⟨_,p.conjugate fg ha ga hf,by simp,?_⟩
  intro i
  rw [← gx i]
  simp [d,gy]

theorem clear_move {g : G} (fg : Fixes G E g) (ga : g.val a ∈ A)
    (hx : Clear G A E x a) (gx : ∀ i, g.val (x i) = u i) : Clear G A E u (g.val a) := by
  have inv := p.at_marker fg hx.1.1 ga
  refine ⟨⟨ga,fun z hz => ?_⟩,fun i => ?_⟩
  · simpa only [fg z hz] using (inv z).not.mpr (hx.1.2 z hz)
  · simpa only [gx i] using (inv (x i)).not.mpr (hx.2 i)

variable [Finite ι]

theorem at_any (r : Nearby G A E x y) (hx : Clear G A E x a) (hy : Clear G A E y a) :
    MatchOrbit (exteriorGroup G A E a) ∅ x y := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨b,hb,kb,m⟩ := r
  let T := E ∪ univ.image x ∪ univ.image y
  have avoid : ∀ z ∈ T, z ∉ fibre G A b ∧ z ∉ fibre G A a := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · rcases mem_union.mp h with e|e
      · exact ⟨hb.1.2 z e,hx.1.2 z e⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact ⟨hb.2 i,hx.2 i⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨kb.2 i,hy.2 i⟩
  obtain ⟨g,fg,gb,_⟩ := p.laws.free p.row hb.1.1 hx.1.1 T avoid
  have fe : Fixes G E g := fun z hz => fg z (mem_union_left _ (mem_union_left _ hz))
  have fx (i : ι) : g.val (x i) = x i :=
    fg _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem x (mem_univ i))))
  have fy (i : ι) : g.val (y i) = y i :=
    fg _ (mem_union_right _ (mem_image_of_mem y (mem_univ i)))
  simpa only [gb] using p.carry fe hb.1.1 (gb.symm ▸ hx.1.1) fx fy m

theorem available (x y u : ι → α) :
    ∃ a, Clear G A E x a ∧ Clear G A E y a ∧ Clear G A E u a := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let T := E ∪ univ.image x ∪ univ.image y ∪ univ.image u
  obtain ⟨a,ha⟩ := (p.laws.fresh p.row T).nonempty
  have h : Fresh G A T a := ha
  have base : Fresh G A E a := h.mono (by intro z hz; simp [T,hz])
  exact ⟨a,⟨base,fun i => h.2 _ (by simp [T])⟩,⟨base,fun i => h.2 _ (by simp [T])⟩,
    ⟨base,fun i => h.2 _ (by simp [T])⟩⟩

def relation (ι : Type*) [Finite ι] : Setoid (ι → (Set.univ : Set α)) where
  r x y := Nearby G A E (Subtype.val ∘ x) (Subtype.val ∘ y)
  iseqv := by
    constructor
    · intro x
      obtain ⟨a,h,_,_⟩ := p.available (Subtype.val ∘ x) (Subtype.val ∘ x) (Subtype.val ∘ x)
      exact ⟨a,h,h,MatchOrbit.refl ..⟩
    · rintro x y ⟨a,h,k,m⟩
      exact ⟨a,k,h,m.symm⟩
    · intro x y z h k
      obtain ⟨a,hx,hy,hz⟩ := p.available (Subtype.val ∘ x) (Subtype.val ∘ y) (Subtype.val ∘ z)
      exact ⟨a,hx,hz,(p.at_any h hx hy).trans (p.at_any k hy hz)⟩

theorem mapped {g : G} (fg : Fixes G E g) (gx : ∀ i, g.val (x i) = u i)
    (gy : ∀ i, g.val (y i) = v i) (h : Nearby G A E x y) : Nearby G A E u v := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let T := E ∪ univ.image x ∪ univ.image y
  have sub : (↑p.pads : Set α) ⊆ A ∩ (g⁻¹).val '' A := by
    intro z hz
    refine ⟨p.subset hz,z,p.subset hz,?_⟩
    exact g.val.symm_apply_eq.mpr (fg z (p.kept hz)).symm
  obtain ⟨a,ha,f,ff,fa⟩ := p.laws.bridge p.row (p.row.translate g⁻¹) p.size sub T
  have base : Fresh G A E a := ha.mono (by intro z hz; simp [T,hz])
  have hx : Clear G A E x a := ⟨base,fun i => ha.2 _ (by simp [T])⟩
  have hy : Clear G A E y a := ⟨base,fun i => ha.2 _ (by simp [T])⟩
  have fe : Fixes G E (g*f) := fun z hz =>
    (congrArg g.val (ff z (by simp [T,hz]))).trans (fg z hz)
  have fx (i : ι) : (g*f).val (x i) = u i :=
    (congrArg g.val (ff _ (by simp [T]))).trans (gx i)
  have fy (i : ι) : (g*f).val (y i) = v i :=
    (congrArg g.val (ff _ (by simp [T]))).trans (gy i)
  have moved : (g*f).val a ∈ A := by
    obtain ⟨z,hz,e⟩ := fa
    change g.val (f.val a) ∈ A
    rw [← e]
    simpa using hz
  exact ⟨_,p.clear_move fe moved hx fx,p.clear_move fe moved hy fy,
    p.carry fe ha.1 moved fx fy (p.at_any h hx hy)⟩

theorem invariant (ι : Type*) [Finite ι] :
    Invariant (guard G E) Set.univ (p.relation ι) := by
  intro x y u v m
  obtain ⟨g,⟨hg,fg⟩,e⟩ := m
  let f : G := ⟨g,hg⟩
  have gx (i : ι) : f.val ((Subtype.val ∘ x) i) = (Subtype.val ∘ u) i := e (Sum.inl i)
  have gy (i : ι) : f.val ((Subtype.val ∘ y) i) = (Subtype.val ∘ v) i := e (Sum.inr i)
  exact ⟨p.mapped (g := f) fg gx gy,p.mapped (fixes_inv G (g := f) fg)
    (fun i => f.val.symm_apply_eq.mpr (gx i).symm)
    (fun i => f.val.symm_apply_eq.mpr (gy i).symm)⟩

end Frame
#print axioms Frame.invariant
end KiwiLean.P25a
