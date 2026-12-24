import KiwiLean.R418.SingletonSwitches
import KiwiLean.R418.TupleCodingGrowth

/-! Directly from finite normalized labelled liminf, deduce the actual
singleton no-double-break criterion for every pair of endless mutually
indiscernible subsequences. No Braunfeld--Laskowski theorem, dp-minimality
predicate, or ambient saturated-model structure is assumed. The crucial
fact is that two independently movable windows generate a quadratic
number of singleton cells separated by a linear number of real anchors. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {G : Subgroup (Equiv.Perm α)}

private theorem indisc_subtype {I : ι → α} {S : Set ι} {D : Finset α} :
    OrbitIndiscernibleOn G (I ∘ (Subtype.val : S → ι)) Set.univ D ↔ OrbitIndiscernibleOn G I S D := by
  constructor
  · intro h n p q hp hq
    let a : Fin n ↪o S := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨p j,hp j⟩ : S)) from fun _ _ H => p.strictMono H)
    let b : Fin n ↪o S := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨q j,hq j⟩ : S)) from fun _ _ H => q.strictMono H)
    exact h n a b (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  · intro h n p q _ _
    let v := OrderEmbedding.subtype (· ∈ S)
    exact h n (p.trans v) (q.trans v) (fun j => (p j).property) (fun j => (q j).property)

private theorem arbitrary_finite_row {I : ι → α} {D : Finset α}
    (h : OrbitIndiscernibleOn G I Set.univ D) {τ : Type*} [Fintype τ] [LinearOrder τ]
    (p q : τ ↪o ι) : MatchOrbit G D (I ∘ p) (I ∘ q) := by
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,hg,fix,move⟩ := h _ (e.toOrderEmbedding.trans p) (e.toOrderEmbedding.trans q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,fix,fun j => ?_⟩
  have H := move (e.symm j)
  change g (I (p (e (e.symm j))))=I (q (e (e.symm j))) at H
  change g (I (p j))=I (q j)
  simpa only [e.apply_symm_apply] using H

private theorem move_both (I : ι → α) (J : κ → α)
    (mi : IndiscOverSet G I Set.univ (Set.range J)) (mj : IndiscOverSet G J Set.univ (Set.range I))
    {τ σ : Type*} [Fintype τ] [Fintype σ] [LinearOrder τ] [LinearOrder σ]
    (p p' : τ ↪o ι) (q q' : σ ↪o κ) :
    ∃ g : G, (∀ i, g.val (I (p i)) = I (p' i)) ∧ ∀ j, g.val (J (q j)) = J (q' j) := by
  classical
  let D := univ.image (J ∘ q)
  let E := univ.image (I ∘ p')
  obtain ⟨a,ha,af,am⟩ := arbitrary_finite_row (mi D (by
    rintro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact ⟨_,rfl⟩)) p p'
  obtain ⟨b,hb,bf,bm⟩ := arbitrary_finite_row (mj E (by
    rintro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact ⟨_,rfl⟩)) q q'
  refine ⟨⟨b*a,G.mul_mem hb ha⟩,?_,?_⟩
  · intro i
    change b (a (I (p i))) = I (p' i)
    rw [show a (I (p i))=I (p' i) from am i]
    exact bf _ (mem_image_of_mem (I ∘ p') (mem_univ i))
  · intro i
    change b (a (J (q i))) = J (q' i)
    rw [show a (J (q i))=J (q i) from af _ (mem_image_of_mem (J ∘ q) (mem_univ i))]
    exact bm i

/-- All growth bounds here are on actual injective tuple orbits. Both
anchor arrays may have repeated entries, overlap each other and contain
the singletons they distinguish. -/
private theorem two_switches_grid_count [Infinite ι] [Infinite κ]
    (I : ι → α) (J : κ → α) (y : α) (A : SingletonSwitches G I y) (B : SingletonSwitches G J y)
    (mi : IndiscOverSet G I Set.univ (Set.range J)) (mj : IndiscOverSet G J Set.univ (Set.range I))
    (m n : ℕ) [Finite (TupleOrbits G α n)] (room : m*(A.width+B.width) ≤ n) :
    ∃ d ≤ m*(A.width+B.width), (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let L := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin A.width) ι).some
  let R := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin B.width) κ).some
  choose P hP using A.positions m
  choose Q hQ using B.positions m
  choose g hL hR using fun (i j : Fin m) => move_both I J mi mj (P i) L (Q j) R
  let cell (z : Fin m × Fin m) := (g z.1 z.2).val y
  let left (i : Fin m) (t : Fin A.width) := I (L (toLex (i,t)))
  let right (j : Fin m) (t : Fin B.width) := J (R (toLex (j,t)))
  have readL (s : Fin m) (z : Fin m × Fin m) : A.test (left s) (cell z) ↔ s=z.1 := by
    let src t := I (P z.1 (toLex (s,t)))
    have e : (g z.1 z.2).val ∘ src = left s := funext (fun t => hL z.1 z.2 (toLex (s,t)))
    exact e ▸ ((A.invariant (g z.1 z.2) src y).trans (hP z.1 s))
  have readR (s : Fin m) (z : Fin m × Fin m) : B.test (right s) (cell z) ↔ s=z.2 := by
    let src t := J (Q z.2 (toLex (s,t)))
    have e : (g z.1 z.2).val ∘ src = right s := funext (fun t => hR z.1 z.2 (toLex (s,t)))
    exact e ▸ ((B.invariant (g z.1 z.2) src y).trans (hQ z.2 s))
  have ci : Function.Injective cell := by
    intro u v e
    apply Prod.ext
    · exact (readL u.1 v).mp (e ▸ (readL u.1 u).mpr rfl)
    · exact (readR u.2 v).mp (e ▸ (readR u.2 u).mpr rfl)
  let anchors : (Fin m × Fin A.width) ⊕ (Fin m × Fin B.width) → α :=
    Sum.elim (Function.uncurry left) (Function.uncurry right)
  let D := univ.image anchors
  let C := univ.image cell
  have cap : D.card ≤ m*(A.width+B.width) :=
    (card_image_le (s := univ) (f := anchors)).trans (by simp [Nat.mul_add])
  have cc : C.card = m^2 := by
    simp only [C,card_image_of_injective _ ci,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨D.card,cap,?_⟩
  rw [← cc]
  apply anchored_cell_orbit_count G D C (cap.trans room)
  intro f fix a ha b hb ab
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  have lu : f.val ∘ left u.1 = left u.1 := funext (fun t => fix _ (mem_image_of_mem anchors (mem_univ (Sum.inl (u.1,t)))))
  have ru : f.val ∘ right u.2 = right u.2 := funext (fun t => fix _ (mem_image_of_mem anchors (mem_univ (Sum.inr (u.2,t)))))
  have hl := (A.invariant f (left u.1) (cell u)).mpr ((readL u.1 u).mpr rfl)
  have hr := (B.invariant f (right u.2) (cell u)).mpr ((readR u.2 u).mpr rfl)
  rw [lu,ab] at hl
  rw [ru,ab] at hr
  exact congrArg cell (Prod.ext ((readL _ v).mp hl) ((readR _ v).mp hr))

private theorem endless_min {S : Set ι} (h : Endless S) : NoMinOrder S :=
  ⟨fun i => by obtain ⟨j,hj,hji⟩ := (h.2 _ i.property).1; exact ⟨⟨j,hj⟩,hji⟩⟩

private theorem endless_max {S : Set ι} (h : Endless S) : NoMaxOrder S :=
  ⟨fun i => by obtain ⟨j,hj,hij⟩ := (h.2 _ i.property).2; exact ⟨⟨j,hj⟩,hij⟩⟩

/-- The actual singleton dp-minimality input for the persistent-patch
contact argument follows directly from finite labelled liminf. In
particular this is not conditional on monadic NIP or a coding criterion. -/
theorem finite_labelled_liminf_no_double_break (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι → α) (J : κ → α) : NoDoubleBreak G I J := by
  intro T S hT hS mi mj y
  by_contra! h
  let : Nonempty T := hT.1.to_subtype
  let : Nonempty S := hS.1.to_subtype
  let := endless_min hT
  let := endless_max hT
  let := endless_min hS
  let := endless_max hS
  let i := I ∘ (Subtype.val : T → ι)
  let j := J ∘ (Subtype.val : S → κ)
  have mi' : IndiscOverSet G i Set.univ (Set.range j) := by
    intro D hd
    apply indisc_subtype.mpr
    apply mi D
    intro x hx; obtain ⟨s,rfl⟩ := hd hx; exact ⟨s.val,s.property,rfl⟩
  have mj' : IndiscOverSet G j Set.univ (Set.range i) := by
    intro D hd
    apply indisc_subtype.mpr
    apply mj D
    intro x hx; obtain ⟨s,rfl⟩ := hd hx; exact ⟨s.val,s.property,rfl⟩
  obtain ⟨A⟩ := singleton_switches_of_break i y (fun hm => h.1 (indisc_subtype.mp hm))
  obtain ⟨B⟩ := singleton_switches_of_break j y (fun hm => h.2 (indisc_subtype.mp hm))
  apply growth
  apply anchored_grids_liminf_top G 0 (A.width+B.width)
  intro m n room
  let : Finite (TupleOrbits G α n) := oligo n
  simpa only [Nat.zero_add] using two_switches_grid_count i j y A B mi' mj' m n (by simpa only [Nat.zero_add] using room)

#print axioms finite_labelled_liminf_no_double_break
end KiwiLean.R418
