import KiwiLean.R418.SingletonCriteriaBase
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! A genuinely broken endless indiscernible row contains a finite-window
test that can be positioned at *any* slot of an arbitrarily long list.
The test records inequality of two instances of one fixed pointed-orbit
predicate. Before and after the original window a two-color finite Ramsey
application supplies windows on which that inequality fails. No density,
cut theorem, mutual-indiscernibility or model-completeness premise is used. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def pointedTest (G : Subgroup (Equiv.Perm α)) {k : ℕ} (a : Fin k → α) (y : α)
    (b : Fin k → α) (z : α) : Prop :=
  MatchOrbit G ∅ (Sum.elim a (fun _ : Unit => y)) (Sum.elim b (fun _ : Unit => z))

private theorem pointedTest_self_iff {k : ℕ} (a b : Fin k → α) (y : α) :
    pointedTest G a y b y ↔ MatchOrbit G {y} a b := by
  constructor
  · rintro ⟨g,hg,_,move⟩
    exact ⟨g,hg,fun x hx => (Finset.mem_singleton.mp hx) ▸ move (Sum.inr ()),fun j => move (Sum.inl j)⟩
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|u)
    · exact move j
    · exact fix y (mem_singleton_self _)

private theorem pointedTest_transport {k : ℕ} (a b : Fin k → α) (y z : α) (g : G) :
    pointedTest G a y (g.val ∘ b) (g.val z) ↔ pointedTest G a y b z := by
  have move : MatchOrbit G ∅ (Sum.elim b (fun _ : Unit => z))
      (Sum.elim (g.val ∘ b) (fun _ : Unit => g.val z)) := by
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (j|u) <;> rfl
  exact ⟨fun h => h.trans move.symm,fun h => h.trans move⟩

/-- On an infinite set, one two-valued test on k-term increasing lists is
constant on the sublists of a finite ordered list of any prescribed shape. -/
private theorem homogeneous_for_test {k : ℕ} (B : (Fin k ↪o ι) → Prop)
    (S : Set ι) (hS : S.Infinite) (β : Type*) [Fintype β] [LinearOrder β] :
    ∃ e : β ↪o ι, (∀ a, e a ∈ S) ∧ ∀ p q : Fin k ↪o β, B (p.trans e) ↔ B (q.trans e) := by
  classical
  let c (U : Finset ι) : ℕ := if h : U.card = k then if B (U.orderEmbOfFin h) then 1 else 0 else 0
  have val (p : Fin k ↪o ι) : c (indexBlock p) = if B p then 1 else 0 := by
    simp only [c,dite_eq_left (indexBlock_card p)]
    rw [← orderEmbOfFin_unique' (indexBlock_card p) (indexBlock_mem p)]
  obtain ⟨N,hn⟩ := KiwiLean.R052.ramsey ι 1 k (Fintype.card β)
  obtain ⟨V,hV,hv⟩ := hS.exists_subset_card_eq N
  obtain ⟨U,hU,hu,color,hc⟩ := hn V hv.ge c (by intro X _ e; simp only [c,dite_eq_left e]; split <;> omega)
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hu
  let e := (Fintype.orderIsoFinOfCardEq β rfl).symm.toOrderEmbedding.trans (W.orderEmbOfFin hw)
  have he (a : β) : e a ∈ W := W.orderEmbOfFin_mem hw _
  refine ⟨e,fun a => hV (hU (hW (he a))),?_⟩
  intro p q
  have eq := (hc (indexBlock (p.trans e)) ((indexBlock_subset (fun j => he (p j))).trans hW)
    (indexBlock_card _)).trans (hc (indexBlock (q.trans e))
    ((indexBlock_subset (fun j => he (q j))).trans hW) (indexBlock_card _)).symm
  rw [val,val] at eq
  by_cases h : B (p.trans e) <;> by_cases h' : B (q.trans e) <;> simp_all

private def windowRow {m w : ℕ} (i : Fin m) : Fin w ↪o (Fin m ×ₗ Fin w) :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun j : Fin w => toLex (i,j)) from fun _ _ h =>
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩))

/-- A common test and a uniformly bounded actual anchor row. In the array
for position j exactly that row tests positive at the *same* singleton. -/
structure SingletonSwitches (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  width : ℕ
  test : (Fin width → α) → α → Prop
  invariant : ∀ (g : G) a z, test (g.val ∘ a) (g.val z) ↔ test a z
  positions : ∀ m (j : Fin m), ∃ e : (Fin m ×ₗ Fin width) ↪o ι, ∀ i,
    test (fun t => I (e (toLex (i,t)))) y ↔ i = j

private theorem splice_strict {m w : ℕ} (j : Fin m) (l r : (Fin m ×ₗ Fin w) ↪o ι)
    (c : Fin w ↪o ι) (lo hi : ι) (hl : ∀ a, l a < lo) (hc : ∀ a, lo ≤ c a ∧ c a ≤ hi)
    (hr : ∀ a, hi < r a) (lh : lo ≤ hi) :
    StrictMono (fun a : Fin m ×ₗ Fin w => if (ofLex a).1 < j then l a else if (ofLex a).1 = j then c (ofLex a).2 else r a) := by
  intro a b hab
  have H := Prod.Lex.lt_iff.mp hab
  dsimp only
  split_ifs <;> first
    | exact l.strictMono hab
    | exact r.strictMono hab
    | exact (hl a).trans_le (hc _).1
    | exact ((hl a).trans_le lh).trans (hr b)
    | exact (hc _).2.trans_lt (hr b)
    | exact c.strictMono (H.resolve_left (by omega)).2
    | exfalso; rcases H with H|⟨H,_⟩ <;> omega

/-- The window-extraction theorem used by the direct finite-growth proof
of the singleton dp-minimality criterion. -/
theorem singleton_switches_of_break [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι → α) (y : α) (broken : ¬ OrbitIndiscernibleOn G I Set.univ {y}) :
    Nonempty (SingletonSwitches G I y) := by
  classical
  change ¬∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ (Set.univ : Set ι)) →
    (∀ j, q j ∈ (Set.univ : Set ι)) → MatchOrbit G {y} (I ∘ p) (I ∘ q) at broken
  push Not at broken
  obtain ⟨k,p,q,_,_,hpq⟩ := broken
  let z : ι := Classical.arbitrary ι
  let W := insert z (indexBlock p ∪ indexBlock q)
  have hn : W.Nonempty := ⟨z,mem_insert_self ..⟩
  let E := W.orderIsoOfFin rfl
  let center := W.orderEmbOfFin rfl
  let pW : Fin k ↪o W := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨p j,mem_insert_of_mem
    (mem_union_left _ (indexBlock_mem p j))⟩ : W)) from fun _ _ h => p.strictMono h)
  let qW : Fin k ↪o W := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨q j,mem_insert_of_mem
    (mem_union_right _ (indexBlock_mem q j))⟩ : W)) from fun _ _ h => q.strictMono h)
  let u := pW.trans E.symm.toOrderEmbedding
  let v := qW.trans E.symm.toOrderEmbedding
  have cu (j : Fin k) : center (u j) = p j := congrArg Subtype.val (E.apply_symm_apply (pW j))
  have cv (j : Fin k) : center (v j) = q j := congrArg Subtype.val (E.apply_symm_apply (qW j))
  let ref := I ∘ p
  let test (a : Fin W.card → α) (d : α) := ¬ (pointedTest G ref y (a ∘ u) d ↔ pointedTest G ref y (a ∘ v) d)
  have active : test (I ∘ center) y := by
    have hu : (I ∘ center) ∘ u = ref := funext (fun j => congrArg I (cu j))
    have hv : (I ∘ center) ∘ v = I ∘ q := funext (fun j => congrArg I (cv j))
    change ¬ (pointedTest G ref y ((I ∘ center) ∘ u) y ↔ pointedTest G ref y ((I ∘ center) ∘ v) y)
    rw [hu,hv,pointedTest_self_iff,pointedTest_self_iff]
    exact fun h => hpq (h.mp (MatchOrbit.refl ..))
  refine ⟨⟨W.card,test,?_,?_⟩⟩
  · intro g a d
    change (¬ (pointedTest G ref y (g.val ∘ (a ∘ u)) (g.val d) ↔ pointedTest G ref y (g.val ∘ (a ∘ v)) (g.val d))) ↔ _
    rw [pointedTest_transport,pointedTest_transport]
  · intro m j
    let B (a : Fin k ↪o ι) := pointedTest G ref y (I ∘ a) y
    let lo := W.min' hn
    let hi := W.max' hn
    have bounds (a : Fin W.card) : lo ≤ center a ∧ center a ≤ hi :=
      ⟨W.min'_le _ (W.orderEmbOfFin_mem rfl a),W.le_max' _ (W.orderEmbOfFin_mem rfl a)⟩
    have lh : lo ≤ hi := W.min'_le _ (W.max'_mem hn)
    obtain ⟨l,hl,lconst⟩ := homogeneous_for_test B (Set.Iio lo) (Set.Iio_infinite _) (Fin m ×ₗ Fin W.card)
    obtain ⟨r,hr,rconst⟩ := homogeneous_for_test B (Set.Ioi hi) (Set.Ioi_infinite _) (Fin m ×ₗ Fin W.card)
    let e := OrderEmbedding.ofStrictMono _ (splice_strict j l r center lo hi hl bounds hr lh)
    refine ⟨e,?_⟩
    intro i
    rcases lt_trichotomy i j with h|rfl|h
    · have eq : (fun t => I (e (toLex (i,t)))) = fun t => I (l (toLex (i,t))) := by
        funext t; change I (if i < j then _ else _) = _; rw [ite_eq_left h]
      rw [eq]
      exact ⟨fun bad => (bad (lconst (u.trans (windowRow i)) (v.trans (windowRow i)))).elim,fun hit => (h.ne hit).elim⟩
    · have eq : (fun t => I (e (toLex (i,t)))) = I ∘ center := by
        funext t; change I (if i < i then _ else if i=i then _ else _) = _; rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]; rfl
      rw [eq]
      exact iff_of_true active rfl
    · have eq : (fun t => I (e (toLex (i,t)))) = fun t => I (r (toLex (i,t))) := by
        funext t; change I (if i < j then _ else if i=j then _ else _) = _; rw [ite_eq_right h.not_gt,ite_eq_right h.ne']
      rw [eq]
      exact ⟨fun bad => (bad (rconst (u.trans (windowRow i)) (v.trans (windowRow i)))).elim,fun hit => (h.ne' hit).elim⟩

#print axioms singleton_switches_of_break
end KiwiLean.R418
