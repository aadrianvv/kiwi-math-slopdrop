import KiwiLean.P25a.MarkerClasses

/-! R407 §7. Forgetting the marker on its exterior. A common fresh
marker can test a whole finite list of putatively inequivalent tuples.
The supported exterior at just the original marker bounds the list. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} [Countable α] {G : GroupOn α} {A : Set α} {E : Finset α}
    {a : α}

namespace Frame
variable (p : Frame G A E)
include p

theorem finite (ha : Fresh G A E a) (o : Supported G (fibre G A a)ᶜ)
    (ι : Type*) [Finite ι] : Finite (Quotient (p.relation ι)) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let D := (fibre G A a)ᶜ
  let R := orbit (exteriorGroup G A E a) D ι
  have cg : Closed (support (guard G E) D) := (p.closed.fix _).fix _
  have small := (o.guarded E).residual cg (fun _ hg => hg.2)
  let : Finite (Quotient R) := small.finite _
  let n := Nat.card (Quotient R)
  let Q := Quotient (p.relation ι)
  apply not_infinite_iff_finite.mp
  intro inf
  let : Infinite Q := inf
  let i : Fin (n+1) ↪ Q := Fin.valEmbedding.trans (Infinite.natEmbedding Q)
  let x (j : Fin (n+1)) := Subtype.val ∘ (i j).out
  let T := E ∪ univ.biUnion (fun j => univ.image (x j))
  obtain ⟨b,hb⟩ := (p.laws.fresh p.row T).nonempty
  have fresh : Fresh G A E b := Fresh.mono (show Fresh G A T b from hb) subset_union_left
  have clear (j : Fin (n+1)) : Clear G A E (x j) b := by
    refine ⟨fresh,fun k => hb.2 _ (mem_union_right _ ?_)⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ k)⟩
  obtain ⟨g,fg,ga,_⟩ := p.laws.free p.row fresh.1 ha.1 E
    (fun z hz => ⟨fresh.2 z hz,ha.2 z hz⟩)
  have inv (z : α) : g.val z ∈ fibre G A a ↔ z ∈ fibre G A b := by
    simpa only [ga] using p.at_marker fg fresh.1 (ga.symm ▸ ha.1) z
  let y (j : Fin (n+1)) (k : ι) : D :=
    ⟨g.val (x j k), (inv _).not.mpr ((clear j).2 k)⟩
  let c (j : Fin (n+1)) := Quotient.mk R (y j)
  have inj : Function.Injective c := by
    intro j k e
    obtain ⟨f,hf,d⟩ := (show Moves (exteriorGroup G A E a) (y j) (y k) from Quotient.exact e)
    have m : MatchOrbit (exteriorGroup G A E a) ∅ (Subtype.val ∘ y j) (Subtype.val ∘ y k) :=
      ⟨f,hf,by simp,d⟩
    have eq : (g⁻¹).val a = b := g.val.symm_apply_eq.mpr ga.symm
    have back (j : Fin (n+1)) (l : ι) : (g⁻¹).val ((Subtype.val ∘ y j) l) = x j l :=
      g.val.symm_apply_apply _
    have rel := p.carry (fixes_inv G fg) ha.1 (eq.symm ▸ fresh.1) (back j) (back k) m
    rw [eq] at rel
    apply i.injective
    exact (i j).out_eq.symm.trans ((Quotient.sound
      (show (p.relation ι).r (i j).out (i k).out from ⟨b,clear j,clear k,rel⟩)).trans
        (i k).out_eq)
  have bound : n+1 ≤ n := by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective c inj
  exact Nat.not_succ_le_self n bound

/-- A residual match over the guard without the marker already comes
from the residual of the group supported away from its cell. -/
theorem exterior (ha : Fresh G A E a) (o : Supported G (fibre G A a)ᶜ)
    {ι : Type*} [Finite ι] {x y : ι → ↥((fibre G A a)ᶜ)}
    (m : Moves (residual (guard G E)) x y) : Moves (exteriorGroup G A E a) x y := by
  let toAll (z : ι → ↥((fibre G A a)ᶜ)) (i : ι) : (Set.univ : Set α) :=
    ⟨z i,Set.mem_univ _⟩
  have move : Moves (residual (guard G E)) (toAll x) (toAll y) := by
    obtain ⟨g,hg,e⟩ := m
    exact ⟨g,hg,e⟩
  have h := (p.invariant ι).residual (p.closed.fix _) (fun _ _ _ _ => Set.mem_univ _)
    (p.finite ha o ι) move
  obtain ⟨g,hg,_,e⟩ := p.at_any (x := Subtype.val ∘ toAll x) (y := Subtype.val ∘ toAll y) h
    ⟨ha,fun i => (x i).property⟩ ⟨ha,fun i => (y i).property⟩
  exact ⟨g,hg,e⟩

theorem independent [DecidableEq α] {F : Finset α} (ha : Fresh G A E a)
    (o : Supported G (fibre G A a)ᶜ) (keep : ∀ t ∈ F, t ∉ fibre G A a → t ∈ E) :
    Independent G F E (fibre G A a)ᶜ :=
  Independent.of_tuple p.closed keep (fun _ _ _ => p.exterior ha o)

end Frame
#print axioms Frame.independent
end KiwiLean.P25a
