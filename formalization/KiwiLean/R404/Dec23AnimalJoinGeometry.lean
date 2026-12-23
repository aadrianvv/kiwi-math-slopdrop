import KiwiLean.R404.Dec23AnimalCentral
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Data.Fintype.EquivFin

/-! Join real finite triangular-lattice animals at adjacent extreme-column
sites. No occupied sites overlap. The marked joined animal recovers its
two inputs, with precisely m possible marks in the translated right side. -/
noncomputable section
open Set Function MeasureTheory
open scoped Classical
namespace KiwiLean.R404.Triangular.AnimalJoin

variable {n m : ℕ}

def shift (z : Site) (S : Finset Site) : Finset Site := S.map (Equiv.addLeft z).toEmbedding

theorem mem_shift {z x : Site} {S : Finset Site} : x∈shift z S ↔ ∃ u∈S,z+u=x := by
  simp only [shift,Finset.mem_map,Equiv.toEmbedding_apply]
  rfl

theorem shift_card (z : Site) (S : Finset Site) : (shift z S).card=S.card := Finset.card_map _

def east (a : Animal n) : Site := Classical.choose
  (Finset.exists_max_image a.val Prod.fst ⟨0,a.property.2.1⟩)

def west (a : Animal n) : Site := Classical.choose
  (Finset.exists_min_image a.val Prod.fst ⟨0,a.property.2.1⟩)

theorem east_spec (a : Animal n) : east a∈a.val ∧ ∀ x∈a.val,x.1≤(east a).1 :=
  Classical.choose_spec (Finset.exists_max_image a.val Prod.fst ⟨0,a.property.2.1⟩)

theorem west_spec (a : Animal n) : west a∈a.val ∧ ∀ x∈a.val,(west a).1≤x.1 :=
  Classical.choose_spec (Finset.exists_min_image a.val Prod.fst ⟨0,a.property.2.1⟩)

def offset (a : Animal n) (b : Animal m) : Site := east a+(1,0)-west b

def right (a : Animal n) (b : Animal m) : Finset Site := shift (offset a b) b.val

def joined (a : Animal n) (b : Animal m) : Finset Site := a.val∪right a b

theorem separated (a : Animal n) (b : Animal m) :
    ∀ x∈a.val,∀ y∈right a b,x.1<y.1 := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_shift.mp hy
  have le := (east_spec a).2 x hx
  have ge := (west_spec b).2 v hv
  change x.1 < ((east a).1+1-(west b).1)+v.1
  omega

theorem disjoint (a : Animal n) (b : Animal m) : Disjoint a.val (right a b) :=
  Finset.disjoint_left.mpr fun x hx h => (lt_irrefl (x.1)) (separated a b x hx x h)

theorem right_card (a : Animal n) (b : Animal m) : (right a b).card=m :=
  (shift_card _ _).trans b.property.1

theorem join_card (a : Animal n) (b : Animal m) : (joined a b).card=n+m := by
  rw [joined,Finset.card_union_of_disjoint (disjoint a b),a.property.1,right_card]

theorem touching (a : Animal n) (b : Animal m) : adjacent (east a) (offset a b+west b) := by
  rw [offset,sub_add_cancel]
  left
  exact ⟨by change |(east a).1+1-(east a).1|=1; simp,by simp⟩

theorem connected (a : Animal n) (b : Animal m) :
    ∀ z∈joined a b, Walk (joined a b : Set Site) 0 z := by
  have left (z : Site) (hz : z∈a.val) : Walk (joined a b : Set Site) 0 z :=
    (a.property.2.2 z hz).mono (fun _ hx => Finset.mem_union_left _ hx)
  have incl (z : Site) (hz : z∈b.val) : offset a b+z∈joined a b :=
    Finset.mem_union_right _ (mem_shift.mpr ⟨z,hz,rfl⟩)
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact left _ h
  · obtain ⟨v,hv,rfl⟩ := mem_shift.mp h
    have bridge := (left _ (east_spec a).1).tail (touching a b) (incl _ (west_spec b).1)
    have walk := ((b.property.2.2 _ (west_spec b).1).symm.trans (b.property.2.2 _ hv)).add_left
      (offset a b) (V:=(joined a b : Set Site)) incl
    exact bridge.trans walk

def animal (a : Animal n) (b : Animal m) : Animal (n+m) :=
  ⟨joined a b,join_card a b,Finset.mem_union_left _ a.property.2.1,connected a b⟩

/-- The cardinality on one side determines the cut as a partition of
the occupied sites; no assumption on empty columns is required. -/
theorem unique_cut {L R L' R' : Finset Site}
    (eq : L∪R=L'∪R') (count : L.card=L'.card)
    (sep : ∀ l∈L,∀ r∈R,l.1<r.1) (sep' : ∀ l∈L',∀ r∈R',l.1<r.1) :
    L=L' ∧ R=R' := by
  have sub : L⊆L' := by
    intro x hx
    by_contra xout
    have mem : x∈L'∪R' := eq ▸ Finset.mem_union_left R hx
    have xr := (Finset.mem_union.mp mem).resolve_left xout
    have fail : ¬L'⊆L := fun h =>
      xout ((Finset.eq_of_subset_of_card_le h count.le) ▸ hx)
    obtain ⟨y,hy,yo⟩ := Finset.not_subset.mp fail
    have mem' : y∈L∪R := eq.symm ▸ Finset.mem_union_left R' hy
    have yr := (Finset.mem_union.mp mem').resolve_left yo
    exact (lt_asymm (sep x hx y yr)) (sep' y hy x xr)
  have same := Finset.eq_of_subset_of_card_le sub count.ge
  subst L'
  refine ⟨rfl,Finset.ext fun x => ⟨?_,?_⟩⟩
  · intro hx
    have h : x∈L∪R' := eq ▸ Finset.mem_union_right L hx
    exact (Finset.mem_union.mp h).resolve_left fun bad => (lt_irrefl _) (sep x bad x hx)
  · intro hx
    have h : x∈L∪R := eq.symm ▸ Finset.mem_union_right L hx
    exact (Finset.mem_union.mp h).resolve_left fun bad => (lt_irrefl _) (sep' x bad x hx)

def index (S : Finset Site) (m : ℕ) (size : S.card=m) : S ≃ Fin m :=
  Fintype.equivFinOfCardEq (by simpa using size)

def mark (a : Animal n) (b : Animal m) : Fin m :=
  index (right a b) m (right_card a b) ⟨offset a b,
    mem_shift.mpr ⟨0,b.property.2.1,add_zero _⟩⟩

def encode (p : Animal n × Animal m) : Animal (n+m) × Fin m :=
  (animal p.1 p.2,mark p.1 p.2)

private theorem marked_offset_eq {a a' : Animal n} {b b' : Animal m}
    (same : right a b=right a' b') (marks : mark a b=mark a' b') :
    offset a b=offset a' b' := by
  let S:=right a b
  let z:S:=⟨offset a b,mem_shift.mpr ⟨0,b.property.2.1,add_zero _⟩⟩
  have consistency (S T : Finset Site) (st : S=T) (s:S) (t:T)
      (hS:S.card=m) (hT:T.card=m) (eq : (index S m hS) s=(index T m hT) t) :
      s.val=t.val := by
    subst T
    exact congrArg Subtype.val ((index S m hS).injective eq)
  exact consistency _ _ same z ⟨offset a' b',mem_shift.mpr ⟨0,b'.property.2.1,add_zero _⟩⟩
    (right_card a b) (right_card a' b') marks

theorem encode_injective : Injective (encode (n:=n) (m:=m)) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have unions : joined a b=joined a' b' := congrArg (fun p : Animal (n+m) × Fin m => p.1.val) h
  obtain ⟨left,right⟩ := unique_cut unions (a.property.1.trans a'.property.1.symm)
    (separated a b) (separated a' b')
  have offs := marked_offset_eq right (congrArg Prod.snd h)
  have backs : b.val=b'.val := by
    ext x
    have test (u x : Site) (S : Finset Site) : u+x∈shift u S ↔ x∈S := by
      rw [mem_shift]
      constructor
      · rintro ⟨y,hy,e⟩
        exact add_left_cancel e ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    change shift (offset a b) b.val=shift (offset a' b') b'.val at right
    rw [←offs] at right
    rw [← test (offset a b) x b.val,right,test]
  exact Prod.ext (Subtype.ext left) (Subtype.ext backs)

#print axioms touching
#print axioms unique_cut
#print axioms encode_injective
end KiwiLean.R404.Triangular.AnimalJoin
