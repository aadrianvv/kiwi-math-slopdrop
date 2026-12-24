import KiwiLean.R418.MutualCutBridge
import KiwiLean.R418.SingletonCutBase
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic
import KiwiLean.R418.SingletonCriteriaBase
import Mathlib.Order.Interval.Set.OrdConnected
import KiwiLean.R418.TupleCodingGrowth

/-! Reconstruction of the exact one-exception cut from local coordinate
changes in a linear index order. An interval is bad when changing one
coordinate of an increasing tuple between its endpoints changes the orbit
over the singleton, with arbitrary unchanged finite padding. The
hypothesis that no two such intervals are disjoint is explicitly
separate from its finite-growth proof. No density/completion needed. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

def BadSingletonInterval (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) (a b : ι) : Prop :=
  a < b ∧ ∃ (n : ℕ) (p q : Fin n ↪o ι) (i : Fin n), p i = a ∧ q i = b ∧
    (∀ j, j ≠ i → p j = q j) ∧ ¬ MatchOrbit G {y} (I ∘ p) (I ∘ q)

private def minPrefix {n : ℕ} (p q : Fin n ↪o ι) (r : ℕ) : Fin n ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun j : Fin n => if j.val < r then min (p j) (q j) else p j) by
    intro i j h
    dsimp only
    split_ifs with hi hj hj
    · exact lt_min ((min_le_left ..).trans_lt (p.strictMono h)) ((min_le_right ..).trans_lt (q.strictMono h))
    · exact (min_le_left ..).trans_lt (p.strictMono h)
    · exact False.elim (hi (lt_trans h hj))
    · exact p.strictMono h)

private theorem match_minPrefix {I : ι → α} {y : α} {n : ℕ} (p q : Fin n ↪o ι)
    (agree : ∀ i, ¬ BadSingletonInterval G I y (min (p i) (q i)) (p i)) (r : ℕ) :
    MatchOrbit G {y} (I ∘ p) (I ∘ minPrefix p q r) := by
  induction r with
  | zero =>
    have e : (I ∘ minPrefix p q 0) = I ∘ p := by
      funext i; simp [minPrefix,Function.comp_apply]
    rw [e]; exact MatchOrbit.refl ..
  | succ r ih =>
    apply ih.trans
    have same (j : Fin n) (hj : j.val ≠ r) : minPrefix p q r j = minPrefix p q (r+1) j := by
      change (if j.val < r then _ else _) = (if j.val < r+1 then _ else _)
      by_cases h : j.val < r <;> simp [h,show j.val < r+1 ↔ j.val < r by omega]
    by_cases hr : r < n
    · let i : Fin n := ⟨r,hr⟩
      have ha : minPrefix p q (r+1) i = min (p i) (q i) := ite_eq_left (by dsimp [i]; omega)
      have hb : minPrefix p q r i = p i := ite_eq_right (by dsimp [i]; omega)
      rcases (min_le_left (p i) (q i)).lt_or_eq with h|h
      · by_contra no
        apply agree i
        refine ⟨h,n,minPrefix p q (r+1),minPrefix p q r,i,ha,hb,?_,fun hm => no hm.symm⟩
        intro j hj
        exact (same j (fun he => hj (Fin.ext he))).symm
      · have he : I ∘ minPrefix p q r = I ∘ minPrefix p q (r+1) := by
          funext j
          by_cases hj : j=i
          · subst j; exact congrArg I ((hb.trans h.symm).trans ha.symm)
          · exact congrArg I (same j (fun eq => hj (Fin.ext eq)))
        rw [he]; exact MatchOrbit.refl ..
    · have he : I ∘ minPrefix p q r = I ∘ minPrefix p q (r+1) := by
        funext j; exact congrArg I (same j (by have := j.isLt; omega))
      rw [he]; exact MatchOrbit.refl ..

/-- A pairwise-intersecting collection of actual bad coordinate intervals
produces a Dedekind cut with at most one omitted index and the exact joint
left/right orbit-profile property needed downstream. -/
theorem one_exception_cut_of_intersecting_intervals (I : ι → α) (y : α)
    (cross : ∀ a b c d, BadSingletonInterval G I y a b → BadSingletonInterval G I y c d → ¬ b < c) :
    ∃ (C : SplitProfile G I y) (e : Option ι), ∀ j, some j ≠ e → j ∈ C.L ∪ C.R := by
  classical
  let L : Set ι := {s | ∃ a b, BadSingletonInterval G I y a b ∧ s < a}
  let R : Set ι := {s | ∃ u, u < s ∧ u ∉ L}
  have lower : IsLowerSet L := by
    rintro a b hab ⟨c,d,hc,ha⟩
    exact ⟨c,d,hc,hab.trans_lt ha⟩
  have upper : IsUpperSet R := by
    rintro a b hab ⟨u,hu,hn⟩; exact ⟨u,hu.trans_le hab,hn⟩
  have dis : Disjoint L R := Set.disjoint_left.mpr (by rintro x hx ⟨u,hu,hn⟩; exact hn (lower hu.le hx))
  have miss (x z : ι) (hx : x ∉ L ∪ R) (hz : z ∉ L ∪ R) : x=z := by
    rcases lt_trichotomy x z with h|h|h
    · exact False.elim (hz (Or.inr ⟨x,h,fun H => hx (Or.inl H)⟩))
    · exact h
    · exact False.elim (hx (Or.inr ⟨z,h,fun H => hz (Or.inl H)⟩))
  obtain ⟨e,he⟩ : ∃ e : Option ι, ∀ j, some j ≠ e → j ∈ L ∪ R := by
    by_cases all : ∀ x, x ∈ L ∪ R
    · exact ⟨none,fun j _ => all j⟩
    · obtain ⟨x,hx⟩ := Classical.not_forall.mp all
      exact ⟨some x,fun j h => by by_contra no; exact h (congrArg some (miss j x no hx))⟩
  have hfinite : (L ∪ R)ᶜ.Finite := by
    cases e with
    | none => exact Set.finite_empty.subset (fun x hx => False.elim (hx (he x (by simp))))
    | some x =>
      apply (Set.finite_singleton x).subset
      intro a ha
      by_contra no
      exact ha (he a (fun h => no (Set.mem_singleton_iff.mpr (Option.some.inj h))))
  have notL {a b : ι} (hb : b ∈ L) : ¬ BadSingletonInterval G I y a b := by
    obtain ⟨c,d,bad,lt⟩ := hb
    exact fun h => cross a b c d h bad lt
  have notR {a b : ι} (ha : a ∈ R) : ¬ BadSingletonInterval G I y a b := by
    obtain ⟨s,lt,out⟩ := ha
    exact fun bad => out ⟨a,b,bad,lt⟩
  refine ⟨⟨L,R,lower,upper,dis,hfinite,?_⟩,e,he⟩
  intro n p q hp hq cnt
  have slots := equal_leftSlots lower p q cnt
  have agree (i : Fin n) : p i ∈ L ↔ q i ∈ L := by
    rw [← mem_leftSlots L p i,← mem_leftSlots L q i,slots]
  have no (x z : ι) (hx : x∈L ∪ R) (hz : z∈L ∪ R) (iffL : x∈L ↔ z∈L) :
      ¬ BadSingletonInterval G I y (min x z) x := by
    rcases hx with hx|hx
    · exact notL hx
    · have hnot := fun h => (Set.disjoint_left.mp dis) h hx
      have hr := hz.resolve_left (fun H => hnot (iffL.mpr H))
      rcases le_total x z with h|h
      · rw [min_eq_left h]; exact notR hx
      · rw [min_eq_right h]; exact notR hr
  have h1 := match_minPrefix p q (fun i => no _ _ (hp i) (hq i) (agree i)) n
  have h2 := match_minPrefix q p (fun i => no _ _ (hq i) (hp i) (agree i).symm) n
  have eq : I ∘ minPrefix p q n = I ∘ minPrefix q p n := by
    funext j
    change I (if j.val < n then min _ _ else _) = I (if j.val < n then min _ _ else _)
    rw [ite_eq_left j.isLt,ite_eq_left j.isLt,min_comm]
  exact h1.trans (eq.symm ▸ h2.symm)

#print axioms one_exception_cut_of_intersecting_intervals
end KiwiLean.R418

/-! Two families of windows can be made monochromatic in their active
coordinate *simultaneously for all possible opposite tuples*, including
anchor entries that lie inside the other test's interval. The second
reservoir is made large enough first, the first is then thinned against
that entire finite reservoir, and only then is the second one thinned
against the now bounded first family. -/
namespace KiwiLean.R418
open Finset
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

abbrev WingSlots (m w : ℕ) := Fin m ×ₗ Fin w
abbrev WingKeys (m w : ℕ) := Fin w ⊕ Fin 2 × WingSlots m w

/-- Labels for entries of either the center or one of the neutral wings. -/
def wingValue {σ : Type*} [LinearOrder σ] {m w : ℕ} (center : Fin w → σ)
    (wings : Fin 2 → WingSlots m w ↪o σ) : WingKeys m w → σ :=
  Sum.elim center (fun z => wings z.1 z.2)

private theorem ordered_infinite_color {σ c : Type*} [LinearOrder σ] [Finite c] (S : Set σ)
    (hs : S.Infinite) (color : σ → c) (τ : Type*) [Fintype τ] [LinearOrder τ] :
    ∃ e : τ ↪o σ, (∀ a, e a ∈ S) ∧ ∀ a b, color (e a)=color (e b) := by
  let : Infinite S := hs.to_subtype
  obtain ⟨col,hc⟩ := Finite.exists_infinite_fiber (color ∘ (Subtype.val : S → σ))
  let T := (color ∘ (Subtype.val : S → σ)) ⁻¹' ({col} : Set c)
  let : Infinite T := hc
  let f := (nonempty_orderEmbedding_of_finite_infinite τ T).some
  let g : T ↪o σ := (OrderEmbedding.subtype (· ∈ T)).trans (OrderEmbedding.subtype (· ∈ S))
  exact ⟨f.trans g,fun a => (f a).val.property,fun a b => (f a).property.trans (f b).property.symm⟩

private theorem ordered_finite_color {σ c : Type*} [LinearOrder σ] [Fintype c] [Nonempty c]
    (pool : Finset σ) (color : σ → c) (τ : Type*) [Fintype τ] [LinearOrder τ]
    (room : Fintype.card c * Fintype.card τ ≤ pool.card) :
    ∃ e : τ ↪o σ, (∀ a, e a ∈ pool) ∧ ∀ a b, color (e a)=color (e b) := by
  classical
  obtain ⟨col,_,hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=pool) (t:=(univ : Finset c)) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa only [card_univ] using room)
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hc
  let e := (Fintype.orderIsoFinOfCardEq τ rfl).symm.toOrderEmbedding.trans (V.orderEmbOfFin hv)
  have he (j : τ) := mem_filter.mp (hV (V.orderEmbOfFin_mem hv ((Fintype.orderIsoFinOfCardEq τ rfl).symm j)))
  exact ⟨e,fun j => (he j).1,fun i j => (he i).2.trans (he j).2.symm⟩

theorem coupled_neutral_wings (A : Fin 2 → Set ι) (B : Fin 2 → Set κ)
    (aInf : ∀ s, (A s).Infinite) (bInf : ∀ s, (B s).Infinite) {w v : ℕ}
    (cA : Fin w → ι) (cB : Fin v → κ) (testA : ι → (Fin v → κ) → Prop)
    (testB : κ → (Fin w → ι) → Prop) (m : ℕ) :
    ∃ (l : Fin 2 → WingSlots m w ↪o ι) (r : Fin 2 → WingSlots m v ↪o κ),
      (∀ s t, l s t ∈ A s) ∧ (∀ s t, r s t ∈ B s) ∧
      (∀ s a b (z : Fin v → WingKeys m v),
        testA (l s a) (wingValue cB r ∘ z) ↔ testA (l s b) (wingValue cB r ∘ z)) ∧
      (∀ s a b (z : Fin w → WingKeys m w),
        testB (r s a) (wingValue cA l ∘ z) ↔ testB (r s b) (wingValue cA l ∘ z)) := by
  classical
  let C := (Fin w → WingKeys m w) → Prop
  let n := Fintype.card C * Fintype.card (WingSlots m v)
  choose P hP hn using fun s => (bInf s).exists_subset_card_eq n
  let R := univ.image cB ∪ univ.biUnion P
  let colA (x : ι) (addr : Fin v → R) : Prop := testA x (Subtype.val ∘ addr)
  choose l hl monoL using fun s => ordered_infinite_color (A s) (aInf s) colA (WingSlots m w)
  let colB (x : κ) (addr : Fin w → WingKeys m w) : Prop := testB x (wingValue cA l ∘ addr)
  choose r hr monoR using fun s => ordered_finite_color (P s) colB (WingSlots m v)
    (show Fintype.card C * Fintype.card (WingSlots m v) ≤ (P s).card from (hn s).ge)
  have covered (x : WingKeys m v) : wingValue cB r x ∈ R := by
    rcases x with t|⟨s,t⟩
    · exact mem_union_left _ (mem_image_of_mem cB (mem_univ t))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨s,mem_univ _,hr s t⟩)
  refine ⟨l,r,hl,fun s t => hP s (hr s t),?_,?_⟩
  · intro s a b z
    let addr (t : Fin v) : R := ⟨wingValue cB r (z t),covered _⟩
    exact Iff.of_eq (congrFun (monoL s a b) addr)
  · intro s a b z
    exact Iff.of_eq (congrFun (monoR s a b) z)

#print axioms coupled_neutral_wings
end KiwiLean.R418

/-! Any finite order-preserving relabelling of an indiscernible row
transports its entries. A convex open gap therefore remains indiscernible
over arbitrary named exterior entries, and disjoint gaps may be moved
independently while fixing common finite padding. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

theorem indisc_finite_order_transport {I : ι → α} {D : Finset α}
    (ind : OrbitIndiscernibleOn G I Set.univ D) {τ : Type*} [Fintype τ]
    (p q : τ → ι) (pinj : Function.Injective p) (ord : ∀ i j, p i < p j → q i < q j) :
    MatchOrbit G D (I ∘ p) (I ∘ q) := by
  let : LinearOrder τ := LinearOrder.lift' p pinj
  let P : τ ↪o ι := .ofStrictMono p (fun _ _ h => h)
  let Q : τ ↪o ι := .ofStrictMono q (fun a b h => ord a b h)
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,hg,fix,move⟩ := ind _ (e.toOrderEmbedding.trans P) (e.toOrderEmbedding.trans Q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,fix,fun j => ?_⟩
  have H := move (e.symm j)
  change g (I (p (e (e.symm j))))=I (q (e (e.symm j))) at H
  change g (I (p j))=I (q j)
  simpa only [e.apply_symm_apply] using H

theorem convex_gap_indiscernible [DecidableEq α] {I : ι → α} {D E : Finset α} (ind : OrbitIndiscernibleOn G I Set.univ D)
    {S : Set ι} (conv : S.OrdConnected) (outside : ∀ a ∈ E, ∃ t ∉ S, I t=a) :
    OrbitIndiscernibleOn G I S (D ∪ E) := by
  classical
  choose t out ht using fun a : E => outside a.val a.property
  have inj : Function.Injective t := fun a b eq => Subtype.ext ((ht a).symm.trans ((congrArg I eq).trans (ht b)))
  intro n p q hp hq
  let u := Sum.elim (p : Fin n → ι) t
  let v := Sum.elim (q : Fin n → ι) t
  have ui : Function.Injective u := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (p.injective he)
    · exact False.elim (out b ((show p a = t b from he) ▸ hp a))
    · exact False.elim (out a ((show t a = p b from he).symm ▸ hp b))
    · exact congrArg Sum.inr (inj he)
  have ord : ∀ a b, u a < u b → v a < v b := by
    rintro (i|i) (j|j) h
    · exact q.strictMono (p.lt_iff_lt.mp h)
    · by_contra! no
      exact out j (conv.out (hp i) (hq i) ⟨le_of_lt (show p i<t j from h),no⟩)
    · by_contra! no
      exact out i (conv.out (hq j) (hp j) ⟨no,le_of_lt (show t i<p j from h)⟩)
    · exact h
  obtain ⟨g,hg,fix,mv⟩ := indisc_finite_order_transport ind u v ui ord
  refine ⟨g,hg,?_,fun i => mv (Sum.inl i)⟩
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact fix z h
  · have H : g (I (t ⟨z,h⟩))=I (t ⟨z,h⟩) := mv (Sum.inr ⟨z,h⟩)
    rwa [ht] at H

private theorem match_finite_in_gap {I : ι → α} {S : Set ι} {τ : Type*} [LinearOrder τ] [Fintype τ] {P : Finset α}
    (h : OrbitIndiscernibleOn G I S P) (f g : τ ↪o ι) (hf : ∀j, f j∈S) (hg : ∀j, g j∈S) :
    MatchOrbit G P (I ∘ f) (I ∘ g) := by
  let o := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨u,hu,fix,mv⟩ := h _ (o.toOrderEmbedding.trans f) (o.toOrderEmbedding.trans g)
    (fun j => hf _) (fun j => hg _)
  refine ⟨u,hu,fix,fun j => ?_⟩
  have H := mv (o.symm j)
  change u (I (f (o (o.symm j))))=I (g (o (o.symm j))) at H
  change u (I (f j))=I (g j)
  simpa only [o.apply_symm_apply] using H

/-- Two ordered gaps of the *same* original indiscernible sequence may
be spliced separately at any finite positions, without paying for an
automorphism fixing an infinite opposite segment. -/
theorem move_two_convex_gaps [DecidableEq α] {I : ι → α} {D E : Finset α} (ind : OrbitIndiscernibleOn G I Set.univ D)
    {S T : Set ι} (sconv : S.OrdConnected) (tconv : T.OrdConnected)
    (dis : Disjoint S T) (outside : ∀ a ∈ E, ∃ t ∉ S ∪ T, I t=a)
    {u v : Type*} [Fintype u] [Fintype v] [LinearOrder u] [LinearOrder v]
    (a a' : u ↪o ι) (b b' : v ↪o ι) (ha : ∀j, a j ∈ S) (ha' : ∀j, a' j ∈ S)
    (hb : ∀j, b j ∈ T) (hb' : ∀j, b' j ∈ T) :
    ∃ g : G, (∀x∈D ∪ E, g.val x=x) ∧ (∀i, g.val (I (a i))=I (a' i)) ∧ ∀j, g.val (I (b j))=I (b' j) := by
  classical
  let A := univ.image (I ∘ a')
  let B := univ.image (I ∘ b)
  have ai : OrbitIndiscernibleOn G I S (D ∪ (E ∪ B)) := convex_gap_indiscernible ind sconv (by
    intro x hx
    rcases mem_union.mp hx with he|h
    · obtain ⟨t,nt,rfl⟩ := outside x he; exact ⟨t,fun z => nt (Or.inl z),rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨b j,fun z => Set.disjoint_left.mp dis z (hb j),rfl⟩)
  have bi : OrbitIndiscernibleOn G I T (D ∪ (E ∪ A)) := convex_gap_indiscernible ind tconv (by
    intro x hx
    rcases mem_union.mp hx with he|h
    · obtain ⟨t,nt,rfl⟩ := outside x he; exact ⟨t,fun z => nt (Or.inr z),rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨a' j,fun z => Set.disjoint_left.mp dis (ha' j) z,rfl⟩)
  obtain ⟨f,hf,ff,fm⟩ := match_finite_in_gap ai a a' ha ha'
  obtain ⟨g,hg,gf,gm⟩ := match_finite_in_gap bi b b' hb hb'
  refine ⟨⟨g*f,G.mul_mem hg hf⟩,?_,?_,?_⟩
  · intro x hx
    change g (f x)=x
    rw [ff x (by simpa only [← union_assoc] using (mem_union_left B hx)),
      gf x (by simpa only [← union_assoc] using (mem_union_left A hx))]
  · intro j
    change g (f (I (a j)))=I (a' j)
    rw [show f (I (a j))=I (a' j) from fm j]
    exact gf _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem (I ∘ a') (mem_univ j))))
  · intro j
    change g (f (I (b j)))=I (b' j)
    rw [show f (I (b j))=I (b j) from ff _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem (I ∘ b) (mem_univ j))))]
    exact gm j

#print axioms move_two_convex_gaps
end KiwiLean.R418

/-! A quantitative actual-action obstruction which descends through a
finite-coordinate coding, even if the coded tuple sort itself has
superfactorial growth. The counted cells remain actual singletons. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β : Type*}

structure RigidSquare (G : Subgroup (Equiv.Perm α)) (y : α) (m : ℕ) where
  anchors : Finset α
  cell : Fin m × Fin m → α
  mobile : ∀u, ∃g : G, g.val y=cell u
  separate : ∀f : G, (∀x∈anchors,f.val x=x) → ∀u v, f.val (cell u)=cell v → u=v

theorem rigid_squares_liminf_top (G : Subgroup (Equiv.Perm α)) (y : α)
    (oligo : ∀n, Finite (TupleOrbits G α n)) (p l : ℕ)
    (tables : ∀m, ∃table : RigidSquare G y m, table.anchors.card ≤ p+m*l) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  classical
  apply anchored_grids_liminf_top G p l
  intro m n room
  let : Finite (TupleOrbits G α n) := oligo n
  obtain ⟨T,ht⟩ := tables m
  have ci : Function.Injective T.cell := fun u v h => T.separate 1 (by simp) u v h
  let C := univ.image T.cell
  have cc : C.card=m^2 := by simp only [C,card_image_of_injective _ ci,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨T.anchors.card,ht,?_⟩
  rw [← cc]
  apply anchored_cell_orbit_count G T.anchors C (ht.trans room)
  intro f fix a ha b hb eq
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact congrArg T.cell (T.separate f fix u v eq)

/-- Passing to a group acting on points and tuplified points may inflate
the growth of its ambient action. A rigid square on the point sort
nevertheless descends with just a bounded anchor-width loss; fixed base
parameters cost a fixed additive term. -/
theorem rigid_square_coordinate_descent (G : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β))
    (point : α ↪ β) (named : Finset α) (support : β → Finset α) (width : ℕ)
    (size : ∀b, (support b).card ≤ width)
    (lift : ∀g : G, (∀x∈named,g.val x=x) → ∃h : H,
      (∀x, h.val (point x)=point (g.val x)) ∧ ∀b, (∀x∈support b,g.val x=x) → h.val b=b)
    (real : ∀h : H, ∃g : G, ∀x, h.val (point x)=point (g.val x))
    (y : α) {m : ℕ} (T : RigidSquare H (point y) m) :
    ∃ S : RigidSquare G y m, S.anchors.card ≤ named.card + width*T.anchors.card := by
  classical
  choose h cell using T.mobile
  choose g track using fun u => real (h u)
  let c (u : Fin m × Fin m) := (g u).val y
  have key (u : Fin m × Fin m) : point (c u)=T.cell u := (track u y).symm.trans (cell u)
  let D := named ∪ T.anchors.biUnion support
  have cap : D.card ≤ named.card+width*T.anchors.card := (card_union_le ..).trans (Nat.add_le_add_left
    ((card_biUnion_le ..).trans (calc
      ∑ b ∈ T.anchors, (support b).card ≤ ∑ _b ∈ T.anchors, width := sum_le_sum (fun b _ => size b)
      _ = width*T.anchors.card := by simp [Nat.mul_comm])) _)
  refine ⟨⟨D,c,fun u => ⟨g u,rfl⟩,?_⟩,cap⟩
  intro f fix u v eq
  obtain ⟨k,kg,ks⟩ := lift f (fun x hx => fix x (mem_union_left _ hx))
  apply T.separate k (fun b hb => ks b (fun x hx => fix x (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hx⟩)))) u v
  rw [← key,← key,kg,eq]

#print axioms rigid_square_coordinate_descent
end KiwiLean.R418
