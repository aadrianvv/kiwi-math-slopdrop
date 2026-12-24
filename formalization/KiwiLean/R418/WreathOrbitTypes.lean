import KiwiLean.R418.WreathSeries
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Equiv.Sum

/-! Actual orbit classification at a symmetric wreath node. A finitely
decorated family of copies has a finite support, with each occupied
copy carrying a nonempty configuration in X. Matching means one actual
permutation of the copy indices and an actual, independently specified
group element on every copy. Orbit multiplicities classify these
objects. In particular no inconsistent canonical numbering of local
representatives is assumed. -/
namespace KiwiLean.R418
open Finset MulAction
variable {κ X G : Type*} [Group G] [MulAction G X]

structure OccupiedCopies (κ X : Type*) where
  support : Finset κ
  decorations : support → X

def OrdinaryWreathMatch (G : Type*) [Group G] [MulAction G X] (a b : OccupiedCopies κ X) : Prop :=
  ∃ (σ : Equiv.Perm κ) (support : ∀j,j∈a.support ↔ σ j∈b.support) (moves : κ→G),
    ∀i : a.support, moves i.val • a.decorations i = b.decorations ⟨σ i.val,(support i.val).mp i.property⟩

def copyOrbitLabel (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) (i : a.support) : orbitRel.Quotient G X :=
  Quotient.mk _ (a.decorations i)

noncomputable def copyMultiplicity (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) (t : orbitRel.Quotient G X) : ℕ :=
  Nat.card {i : a.support // copyOrbitLabel G a i=t}

/-- Equality of multiplicities gives a bijection of *actual* occupied
indices preserving their local orbit. This does not require the index
set or the set of possible decorations to be countable. -/
private noncomputable def occupiedEquiv (a b : OccupiedCopies κ X)
    (eq : ∀t,copyMultiplicity G a t=copyMultiplicity G b t) :
    {e : a.support ≃ b.support // ∀i,copyOrbitLabel G a i=copyOrbitLabel G b (e i)} := by
  classical
  let E (t : orbitRel.Quotient G X) : {i : a.support // copyOrbitLabel G a i=t} ≃ {j : b.support // copyOrbitLabel G b j=t} :=
    Fintype.equivOfCardEq (by simpa only [copyMultiplicity,Nat.card_eq_fintype_card] using eq t)
  let e := (Equiv.sigmaFiberEquiv (copyOrbitLabel G a)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (copyOrbitLabel G b)))
  exact ⟨e,fun i=>(E _ ⟨i,rfl⟩).property.symm⟩

/-- Genuine (possibly overlapping) supports may be matched by an
ambient permutation. Recover the local group moves only after aligning
these supports; extensions outside the occupied copies can be identity. -/
theorem ordinary_wreath_match_iff_multiplicities (a b : OccupiedCopies κ X) :
    OrdinaryWreathMatch G a b ↔ ∀t,copyMultiplicity G a t=copyMultiplicity G b t := by
  classical
  constructor
  · rintro ⟨σ,hs,moves,aligned⟩ t
    let e := σ.subtypeEquiv hs
    have same (i : a.support) : copyOrbitLabel G a i=copyOrbitLabel G b (e i) := by
      symm
      apply Quotient.sound
      exact ⟨moves i.val,aligned i⟩
    exact Nat.card_congr (e.subtypeEquiv fun i => (same i) ▸ Iff.rfl)
  · intro eq
    let e := (occupiedEquiv a b eq).val
    have same : ∀i,copyOrbitLabel G a i=copyOrbitLabel G b (e i) := (occupiedEquiv a b eq).property
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : a.support=>i.val) (fun i : a.support=>(e i).val)
      Subtype.val_injective (Subtype.val_injective.comp e.injective)
    have hs (j : κ) : j∈a.support ↔ σ j∈b.support := by
      constructor
      · intro hj
        rw [show σ j=(e ⟨j,hj⟩).val from hσ ⟨j,hj⟩]
        exact (e ⟨j,hj⟩).property
      · intro hj
        let w := e.symm ⟨σ j,hj⟩
        have hit : σ w.val=σ j := (hσ w).trans (congrArg Subtype.val (e.apply_symm_apply _))
        exact σ.injective hit ▸ w.property
    choose g hg using fun i : a.support => Quotient.exact (same i).symm
    let moves (j : κ) : G := if hj : j∈a.support then g ⟨j,hj⟩ else 1
    refine ⟨σ,hs,moves,?_⟩
    intro i
    have target : e i=⟨σ i.val,(hs i.val).mp i.property⟩ := Subtype.ext (hσ i).symm
    simpa only [moves,dite_eq_left i.property,Subtype.coe_eta,target] using hg i

/-- The multiset code is finitely supported, even when there are
infinitely many distinct local decoration weights and orbit types. -/
noncomputable def wreathOrbitInventory (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) :
    orbitRel.Quotient G X →₀ ℕ := by
  classical
  refine Finsupp.onFinset (univ.image (copyOrbitLabel G a)) (copyMultiplicity G a) ?_
  intro t nz
  by_contra absent
  let : IsEmpty {i : a.support // copyOrbitLabel G a i=t} := ⟨fun i=>absent (i.property ▸ mem_image_of_mem _ (mem_univ i.val))⟩
  exact nz (Nat.card_of_isEmpty)

theorem ordinary_wreath_match_iff_inventory (a b : OccupiedCopies κ X) :
    OrdinaryWreathMatch G a b ↔ wreathOrbitInventory G a = wreathOrbitInventory G b := by
  rw [ordinary_wreath_match_iff_multiplicities]
  exact ⟨fun h=>Finsupp.ext h,fun h i=>DFunLike.congr_fun h i⟩

/-- The true wreath transport relation is a setoid because its two
coordinates are realized by actual permutations, as witnessed above. -/
def wreathBankSetoid (G κ X : Type*) [Group G] [MulAction G X] : Setoid (OccupiedCopies κ X) where
  r := OrdinaryWreathMatch G
  iseqv := ⟨fun a => (ordinary_wreath_match_iff_inventory a a).mpr rfl,
    fun {a b} h=>(ordinary_wreath_match_iff_inventory b a).mpr ((ordinary_wreath_match_iff_inventory a b).mp h).symm,
    fun {a b c} h k=>(ordinary_wreath_match_iff_inventory a c).mpr (((ordinary_wreath_match_iff_inventory a b).mp h).trans ((ordinary_wreath_match_iff_inventory b c).mp k))⟩

/-- Every finite multiplicity vector of *actual base orbits* is
realized on an infinite set of copies. No choice of labellings needs to
be equivariant, and both sides include the empty bank. -/
theorem wreathInventory_surjective [Infinite κ] : Function.Surjective (wreathOrbitInventory G (κ:=κ) (X:=X)) := by
  classical
  intro h
  let Q := orbitRel.Quotient G X
  let S := (r : h.support) × Fin (h r.val)
  let p : S ↪ κ := (Fintype.equivFin S).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding κ))
  let E := univ.map p
  let slot (s : S) : E := ⟨p s,mem_map_of_mem p (mem_univ s)⟩
  let e : S ≃ E := Equiv.ofBijective slot ⟨fun _ _ eq=>p.injective (congrArg Subtype.val eq),by
    intro j
    obtain ⟨r,_,eq⟩ := mem_map.mp j.property
    exact ⟨r,Subtype.ext eq⟩⟩
  let B : OccupiedCopies κ X := ⟨E,fun i=>(e.symm i).1.val.out⟩
  refine ⟨B,Finsupp.ext (fun t=>?_)⟩
  have eval (i : S) : copyOrbitLabel G B (e i)=i.1.val := by
    change Quotient.mk _ (e.symm (e i)).1.val.out=i.1.val
    rw [e.symm_apply_apply,Quotient.out_eq]
  let filt := {i : S // i.1.val=t}
  let E₁ : filt ≃ {j : B.support // copyOrbitLabel G B j=t} := e.subtypeEquiv (fun i=>by rw [eval])
  let E₂ : filt ≃ Fin (h t) := {
    toFun := fun i=>Fin.cast (congrArg (fun r : Q=>h r) i.property) i.val.2
    invFun := fun j=>⟨⟨⟨t,Finsupp.mem_support_iff.mpr (by have := j.isLt; omega)⟩,j⟩,rfl⟩
    left_inv := by rintro ⟨⟨⟨r,hr⟩,j⟩,eq⟩; change r=t at eq; subst t; rfl
    right_inv := fun _=>rfl }
  exact (Nat.card_congr (E₁.symm.trans E₂)).trans (Nat.card_fin _)

/-- Standard multiset inventory theorem *on genuine copy transports*. -/
noncomputable def actualWreathOrbitEquiv [Infinite κ] :
    Quotient (wreathBankSetoid G κ X) ≃ (orbitRel.Quotient G X →₀ ℕ) := by
  let I : Quotient (wreathBankSetoid G κ X) → (orbitRel.Quotient G X →₀ ℕ) := Quotient.lift (wreathOrbitInventory G (κ:=κ) (X:=X)) (fun a b h=>(ordinary_wreath_match_iff_inventory a b).mp h)
  apply Equiv.ofBijective I
  constructor
  · intro x y he
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact Quotient.sound ((ordinary_wreath_match_iff_inventory a b).mpr he)
  · intro t
    obtain ⟨a,ha⟩ := wreathInventory_surjective (G:=G) (κ:=κ) (X:=X) t
    exact ⟨Quotient.mk _ a,ha⟩

#print axioms actualWreathOrbitEquiv
#print axioms ordinary_wreath_match_iff_multiplicities
#print axioms ordinary_wreath_match_iff_inventory
end KiwiLean.R418
