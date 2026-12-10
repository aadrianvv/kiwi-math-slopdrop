module
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Count

/-! A monomial of degree r is its multiset of r variable indices. -/
@[expose] public section
namespace KiwiLean.Audit2_3
open Finset
variable {α : Type*} [DecidableEq α] {r : ℕ}

def shape (m : Sym α r) : Multiset ℕ :=
  m.val.toFinset.val.map (fun a => m.val.count a)

def Divides (q : Sym α 5) (m : Sym α 6) : Prop := q.val ≤ m.val
instance (q : Sym α 5) (m : Sym α 6) : Decidable (Divides q m) := inferInstanceAs (Decidable (q.val ≤ m.val))

def multiplicity (C : Finset (Sym α 6)) (q : Sym α 5) : ℕ := (C.filter (Divides q)).card
def surplus (C : Finset (Sym α 6)) (q : Sym α 5) : ℕ := multiplicity C q - 1
def IsCover (C : Finset (Sym α 6)) : Prop := ∀ q, 0 < multiplicity C q
def typeCount (C : Finset (Sym α r)) (t : Multiset ℕ) := (C.filter fun m => shape m = t).card

theorem divides_iff_exists_cons {q : Sym α 5} {m : Sym α 6} :
    Divides q m ↔ ∃ a, Sym.cons a q = m := by
  constructor
  · intro h
    have h1 : (m.val-q.val).card = 1 := by rw [Multiset.card_sub h, m.property, q.property]
    obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp h1
    refine ⟨a, Subtype.ext ?_⟩
    change a ::ₘ q.val = m.val
    simpa only [ha, Multiset.singleton_add] using Multiset.sub_add_cancel h
  · rintro ⟨a,rfl⟩
    exact Multiset.le_cons_self _ _

variable [Fintype α]
def shadow (m : Sym α 6) : Finset (Sym α 5) := univ.filter fun q => Divides q m
def typeSurplus (C : Finset (Sym α 6)) (t : Multiset ℕ) :=
  ∑ q ∈ univ.filter (fun q : Sym α 5 => shape q = t), surplus C q

noncomputable def shadowEquiv (m : Sym α 6) :
    {a // a ∈ m} ≃ {q // q ∈ shadow m} :=
  Equiv.ofBijective (fun a => ⟨m.erase a.val a.property, mem_filter.mpr
    ⟨mem_univ _, divides_iff_exists_cons.mpr ⟨a.val, Sym.cons_erase a.property⟩⟩⟩) (by
      constructor
      · intro a b hab
        have he : m.erase a.val a.property = m.erase b.val b.property := congrArg Subtype.val hab
        apply Subtype.ext
        apply (Sym.cons_inj_left _ _ (m.erase b.val b.property)).mp
        rw [← he, Sym.cons_erase, he, Sym.cons_erase]
      · rintro ⟨q,hq⟩
        obtain ⟨a,ha⟩ := divides_iff_exists_cons.mp (mem_filter.mp hq).2
        subst m
        exact ⟨⟨a,Sym.mem_cons_self _ _⟩, Subtype.ext (Sym.erase_cons_head _ _ (Sym.mem_cons_self _ _))⟩)

theorem weighted_incidence (C : Finset (Sym α 6)) (w : Sym α 5 → ℕ) :
    ∑ q, w q * multiplicity C q = ∑ m ∈ C, ∑ q ∈ shadow m, w q := by
  classical
  calc
    _ = ∑ q, ∑ m ∈ C, if Divides q m then w q else 0 := by
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.mul_comm, multiplicity]
      rfl
    _ = _ := by rw [sum_comm]; simp only [shadow, sum_filter]

end KiwiLean.Audit2_3
