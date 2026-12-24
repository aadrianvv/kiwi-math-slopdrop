import KiwiLean.R418.SingletonCutTools
import Mathlib.Order.Interval.Set.Infinite

/-! A direct obstruction to two disjoint singleton-cut intervals.
Unlike two independent broken rows, each marker test can use an entire
tuple from the opposite moving window. Coupled finite thinning handles
exactly this two-way dependence. -/
namespace KiwiLean.R418
open Finset Filter
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

structure BufferedWindow (ι : Type*) [LinearOrder ι] where
  width : ℕ
  gap : Set ι
  convex : gap.OrdConnected
  center : Fin width ↪o ι
  lo : Fin width
  hi : Fin width
  center_mem : ∀j, center j ∈ gap
  bounds : ∀j, center lo ≤ center j ∧ center j ≤ center hi
  wings : Fin 2 → Set ι
  infinite : ∀s, (wings s).Infinite
  wing_mem : ∀s, wings s ⊆ gap
  below : ∀x∈wings 0, x < center lo
  above : ∀x∈wings 1, center hi < x

def slidingKey {m w : ℕ} (i k : Fin m) (t : Fin w) : WingKeys m w :=
  if k < i then Sum.inr (0,toLex (k,t)) else if k=i then Sum.inl t else Sum.inr (1,toLex (k,t))

def BufferedWindow.slide (C : BufferedWindow ι) {m : ℕ}
    (l : Fin 2 → WingSlots m C.width ↪o ι) (ins : ∀s t, l s t ∈ C.wings s)
    (i : Fin m) : WingSlots m C.width ↪o ι :=
  .ofStrictMono (fun a : WingSlots m C.width => if (ofLex a).1 < i then l 0 a else
    if (ofLex a).1=i then C.center (ofLex a).2 else l 1 a) (by
    intro a b hab
    have H := Prod.Lex.lt_iff.mp hab
    change (if (ofLex a).1 < i then l 0 a else if (ofLex a).1 = i then C.center (ofLex a).2 else l 1 a) <
      (if (ofLex b).1 < i then l 0 b else if (ofLex b).1=i then C.center (ofLex b).2 else l 1 b)
    have hL z := C.below _ (ins 0 z)
    have hR z := C.above _ (ins 1 z)
    split_ifs <;> first
      | exact (l 0).strictMono hab
      | exact (l 1).strictMono hab
      | exact (hL a).trans_le (C.bounds _).1
      | exact ((hL a).trans_le (C.bounds C.hi).1).trans (hR b)
      | exact (C.bounds _).2.trans_lt (hR b)
      | exact C.center.strictMono (H.resolve_left (by omega)).2
      | exfalso; rcases H with H|⟨H,_⟩ <;> omega)

theorem BufferedWindow.slide_mem (C : BufferedWindow ι) {m : ℕ}
    (l : Fin 2 → WingSlots m C.width ↪o ι) (ins : ∀s t, l s t ∈ C.wings s) (i : Fin m) (z) :
    C.slide l ins i z ∈ C.gap := by
  change (if (ofLex z).1 < i then l 0 z else if (ofLex z).1=i then C.center (ofLex z).2 else l 1 z) ∈ C.gap
  split_ifs <;> first | exact C.wing_mem _ (ins _ _) | exact C.center_mem _

structure DoubleWindowSystem (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  L : BufferedWindow ι
  R : BufferedWindow ι
  disjoint : Disjoint L.gap R.gap
  fixed : Finset α
  exterior : ∀a∈fixed, ∃t ∉ L.gap ∪ R.gap, I t=a
  leftTest : α → (Fin R.width → α) → α → Prop
  rightTest : α → (Fin L.width → α) → α → Prop
  leftInv : ∀ (g : G), (∀a∈fixed,g.val a=a) → ∀x r z, leftTest (g.val x) (g.val ∘ r) (g.val z) ↔ leftTest x r z
  rightInv : ∀ (g : G), (∀a∈fixed,g.val a=a) → ∀x l z, rightTest (g.val x) (g.val ∘ l) (g.val z) ↔ rightTest x l z
  leftBad : ¬ (leftTest (I (L.center L.lo)) (I ∘ R.center) y ↔ leftTest (I (L.center L.hi)) (I ∘ R.center) y)
  rightBad : ¬ (rightTest (I (R.center R.lo)) (I ∘ L.center) y ↔ rightTest (I (R.center R.hi)) (I ∘ L.center) y)

theorem double_window_rigid_square (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α)
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (W : DoubleWindowSystem G I y) (m : ℕ) :
    ∃ table : RigidSquare G y m, table.anchors.card ≤ W.fixed.card+m*(W.L.width+W.R.width) := by
  classical
  let P (x : ι) (r : Fin W.R.width → ι) := W.leftTest (I x) (I ∘ r) y
  let Q (x : ι) (l : Fin W.L.width → ι) := W.rightTest (I x) (I ∘ l) y
  obtain ⟨l,r,lin,rin,lneutral,rneutral⟩ := coupled_neutral_wings W.L.wings W.R.wings W.L.infinite W.R.infinite
    W.L.center W.R.center P Q m
  let A (i : Fin m) := W.L.slide l lin i
  let B (i : Fin m) := W.R.slide r rin i
  have move (i j : Fin m) : ∃g : G, (∀x∈W.fixed,g.val x=x) ∧
      (∀s, g.val (I (A i s))=I (l 0 s)) ∧ ∀t, g.val (I (B j t))=I (r 0 t) := by
    obtain ⟨g,fg,la,rb⟩ := move_two_convex_gaps ind W.L.convex W.R.convex W.disjoint W.exterior
      (A i) (l 0) (B j) (r 0) (W.L.slide_mem l lin i) (fun s => W.L.wing_mem 0 (lin 0 s))
      (W.R.slide_mem r rin j) (fun s => W.R.wing_mem 0 (rin 0 s))
    exact ⟨g,fun x hx => fg x (mem_union_right _ hx),la,rb⟩
  choose g gf gl gr using move
  let cell (z : Fin m × Fin m) := (g z.1 z.2).val y
  let a (s : Fin m) (t : Fin W.L.width) := I (l 0 (toLex (s,t)))
  let b (s : Fin m) (t : Fin W.R.width) := I (r 0 (toLex (s,t)))
  let a' (i s : Fin m) (t : Fin W.L.width) := A i (toLex (s,t))
  let b' (i s : Fin m) (t : Fin W.R.width) := B i (toLex (s,t))
  have Akey (i s) : a' i s=wingValue W.L.center l ∘ slidingKey i s := by
    funext t
    change (if s < i then _ else if s=i then _ else _) = wingValue _ _ (if s < i then _ else if s=i then _ else _)
    split_ifs <;> rfl
  have Bkey (i s) : b' i s=wingValue W.R.center r ∘ slidingKey i s := by
    funext t
    change (if s < i then _ else if s=i then _ else _) = wingValue _ _ (if s < i then _ else if s=i then _ else _)
    split_ifs <;> rfl
  let row (s t : Fin m) (z : α) := ¬ (W.leftTest (a s W.L.lo) (b t) z ↔ W.leftTest (a s W.L.hi) (b t) z)
  let col (s t : Fin m) (z : α) := ¬ (W.rightTest (b t W.R.lo) (a s) z ↔ W.rightTest (b t W.R.hi) (a s) z)
  have readA (z : Fin m × Fin m) (s t : Fin m) :
      row s t (cell z) ↔ ¬ (P (a' z.1 s W.L.lo) (b' z.2 t) ↔ P (a' z.1 s W.L.hi) (b' z.2 t)) := by
    have right : (g z.1 z.2).val ∘ (I ∘ b' z.2 t)=b t := funext (fun k => gr z.1 z.2 _)
    have each (k) : W.leftTest (a s k) (b t) (cell z) ↔ P (a' z.1 s k) (b' z.2 t) := by
      have H := W.leftInv (g z.1 z.2) (gf z.1 z.2) (I (a' z.1 s k)) (I ∘ b' z.2 t) y
      rw [right,show (g z.1 z.2).val (I (a' z.1 s k))=a s k from gl _ _ _] at H
      exact H
    exact not_congr (iff_congr (each _) (each _))
  have readB (z : Fin m × Fin m) (s t : Fin m) :
      col s t (cell z) ↔ ¬ (Q (b' z.2 t W.R.lo) (a' z.1 s) ↔ Q (b' z.2 t W.R.hi) (a' z.1 s)) := by
    have left : (g z.1 z.2).val ∘ (I ∘ a' z.1 s)=a s := funext (fun k => gl z.1 z.2 _)
    have each (k) : W.rightTest (b t k) (a s) (cell z) ↔ Q (b' z.2 t k) (a' z.1 s) := by
      have H := W.rightInv (g z.1 z.2) (gf z.1 z.2) (I (b' z.2 t k)) (I ∘ a' z.1 s) y
      rw [left,show (g z.1 z.2).val (I (b' z.2 t k))=b t k from gr _ _ _] at H
      exact H
    exact not_congr (iff_congr (each _) (each _))
  have detect (u : Fin m × Fin m) : row u.1 u.2 (cell u) ∧ col u.1 u.2 (cell u) := by
    have la : a' u.1 u.1 = W.L.center := by funext t; simp [Akey,slidingKey,wingValue]
    have rb : b' u.2 u.2 = W.R.center := by funext t; simp [Bkey,slidingKey,wingValue]
    rw [readA,readB,la,rb]
    exact ⟨W.leftBad,W.rightBad⟩
  have separate (u v : Fin m × Fin m) (h : row u.1 u.2 (cell v) ∧ col u.1 u.2 (cell v)) : u=v := by
    apply Prod.ext
    · by_contra neq
      apply (readA ..).mp h.1
      rw [Bkey,Akey]
      by_cases lt : u.1 < v.1
      · simpa only [Function.comp_apply,slidingKey,ite_eq_left lt,wingValue,Sum.elim_inr] using
          lneutral 0 (toLex (u.1,W.L.lo)) (toLex (u.1,W.L.hi)) (slidingKey v.2 u.2)
      · simpa only [Function.comp_apply,slidingKey,ite_eq_right lt,ite_eq_right neq,wingValue,Sum.elim_inr] using
          lneutral 1 (toLex (u.1,W.L.lo)) (toLex (u.1,W.L.hi)) (slidingKey v.2 u.2)
    · by_contra neq
      apply (readB ..).mp h.2
      rw [Akey,Bkey]
      by_cases lt : u.2 < v.2
      · simpa only [Function.comp_apply,slidingKey,ite_eq_left lt,wingValue,Sum.elim_inr] using
          rneutral 0 (toLex (u.2,W.R.lo)) (toLex (u.2,W.R.hi)) (slidingKey v.1 u.1)
      · simpa only [Function.comp_apply,slidingKey,ite_eq_right lt,ite_eq_right neq,wingValue,Sum.elim_inr] using
          rneutral 1 (toLex (u.2,W.R.lo)) (toLex (u.2,W.R.hi)) (slidingKey v.1 u.1)
  let anchors : (Fin m × Fin W.L.width) ⊕ (Fin m × Fin W.R.width) → α :=
    Sum.elim (Function.uncurry a) (Function.uncurry b)
  let D := W.fixed ∪ univ.image anchors
  have cap : D.card ≤ W.fixed.card+m*(W.L.width+W.R.width) := (card_union_le ..).trans
    (Nat.add_le_add_left ((card_image_le (s:=univ) (f:=anchors)).trans (by simp [Nat.mul_add])) _)
  refine ⟨⟨D,cell,fun u => ⟨g u.1 u.2,rfl⟩,?_⟩,cap⟩
  intro f fix u v eq
  have fe (d : α) (hd : d∈W.fixed) := fix d (mem_union_left _ hd)
  have lfix k : f.val (a u.1 k)=a u.1 k :=
    fix _ (mem_union_right _ (mem_image_of_mem anchors (mem_univ (Sum.inl (u.1,k)))))
  have rfix k : f.val (b u.2 k)=b u.2 k :=
    fix _ (mem_union_right _ (mem_image_of_mem anchors (mem_univ (Sum.inr (u.2,k)))))
  have lkeep (k) : W.leftTest (a u.1 k) (b u.2) (cell v) ↔ W.leftTest (a u.1 k) (b u.2) (cell u) := by
    have H := W.leftInv f fe (a u.1 k) (b u.2) (cell u)
    rwa [lfix,show f.val ∘ b u.2=b u.2 from funext rfix,eq] at H
  have rkeep (k) : W.rightTest (b u.2 k) (a u.1) (cell v) ↔ W.rightTest (b u.2 k) (a u.1) (cell u) := by
    have H := W.rightInv f fe (b u.2 k) (a u.1) (cell u)
    rwa [rfix,show f.val ∘ a u.1=a u.1 from funext lfix,eq] at H
  exact separate u v ⟨(not_congr (iff_congr (lkeep _) (lkeep _))).mpr (detect u).1,
    (not_congr (iff_congr (rkeep _) (rkeep _))).mpr (detect u).2⟩

theorem double_window_system_liminf_top (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (W : DoubleWindowSystem G I y) : liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ :=
  rigid_squares_liminf_top G y oligo W.fixed.card (W.L.width+W.R.width) (double_window_rigid_square G I y ind W)

#print axioms double_window_rigid_square
#print axioms double_window_system_liminf_top
end KiwiLean.R418

/-! Disjoint bad intervals of the actual dense sequence realize the
two interacting windows. All padding of one test in the other interval
is represented by real coordinates of the other window; only padding
outside both is held fixed. This closes the one-exception singleton cut
directly from the finite labelled liminf. -/
namespace KiwiLean.R418
open Finset Filter
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private structure FrameAt (F : Finset ι) (a b : ι) where
  win : BufferedWindow ι
  first : win.center win.lo=a
  last : win.center win.hi=b
  lowPad : ∀t∈F, t<a → ∀x∈win.gap, t<x
  highPad : ∀t∈F, b<t → ∀x∈win.gap, x<t
  iff_inside : ∀t∈F, t∈win.gap ↔ t∈Set.Icc a b
  addr : ∀t∈F, t∈win.gap → Fin win.width
  addr_eq : ∀t ht h, win.center (addr t ht h)=t

private theorem left_fence [NoMinOrder ι] [DenselyOrdered ι] (F : Finset ι) (a : ι) :
    ∃ z<a, ∀t∈F, t<a → t<z := by
  classical
  let S := F.filter (·<a)
  by_cases ne : S.Nonempty
  · have u : S.max' ne<a := (mem_filter.mp (S.max'_mem ne)).2
    obtain ⟨z,hz,za⟩ := exists_between u
    exact ⟨z,za,fun t ht ha => (S.le_max' t (mem_filter.mpr ⟨ht,ha⟩)).trans_lt hz⟩
  · obtain ⟨z,za⟩ := exists_lt a
    exact ⟨z,za,fun t ht ha => (ne ⟨t,mem_filter.mpr ⟨ht,ha⟩⟩).elim⟩

private theorem right_fence [NoMaxOrder ι] [DenselyOrdered ι] (F : Finset ι) (a : ι) :
    ∃ z, a<z ∧ ∀t∈F, a<t → z<t := by
  classical
  let S := F.filter (a<·)
  by_cases ne : S.Nonempty
  · have u : a<S.min' ne := (mem_filter.mp (S.min'_mem ne)).2
    obtain ⟨z,az,hz⟩ := exists_between u
    exact ⟨z,az,fun t ht ha => hz.trans_le (S.min'_le t (mem_filter.mpr ⟨ht,ha⟩))⟩
  · obtain ⟨z,az⟩ := exists_gt a
    exact ⟨z,az,fun t ht ha => (ne ⟨t,mem_filter.mpr ⟨ht,ha⟩⟩).elim⟩

private noncomputable def interval_frame [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (F : Finset ι) (a b : ι) (ha : a∈F) (hb : b∈F) (ab : a≤b) : FrameAt F a b := by
  classical
  let l := (left_fence F a).choose
  let r := (right_fence F b).choose
  have ll := (left_fence F a).choose_spec
  have rr := (right_fence F b).choose_spec
  let S := F.filter (fun t => t∈Set.Icc a b)
  let e := S.orderIsoOfFin rfl
  let u := S.orderEmbOfFin rfl
  let slot (t : ι) (h : t∈S) := e.symm ⟨t,h⟩
  have atSlot (t : ι) (h : t∈S) : u (slot t h)=t := congrArg Subtype.val (e.apply_symm_apply ⟨t,h⟩)
  have ain : a∈S := mem_filter.mpr ⟨ha,le_rfl,ab⟩
  have bin : b∈S := mem_filter.mpr ⟨hb,ab,le_rfl⟩
  have bounds (j : Fin S.card) : a ≤ u j ∧ u j ≤ b := (mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  let wing (s : Fin 2) := if s=0 then Set.Ioo l a else Set.Ioo b r
  let W : BufferedWindow ι := {
    width := S.card, gap := Set.Ioo l r, convex := Set.ordConnected_Ioo
    center := u, lo := slot a ain, hi := slot b bin
    center_mem := fun j => ⟨ll.1.trans_le (bounds j).1,(bounds j).2.trans_lt rr.1⟩
    bounds := fun j => by simpa only [atSlot] using bounds j
    wings := wing
    infinite := fun s => by by_cases hs : s=0 <;> simp only [wing,hs,ite_true,ite_false] <;> first | exact Set.Ioo_infinite ll.1 | exact Set.Ioo_infinite rr.1
    wing_mem := fun s t ht => by
      by_cases hs : s=0
      · change t∈(if s=0 then Set.Ioo l a else Set.Ioo b r) at ht
        rw [ite_eq_left hs] at ht
        exact ⟨ht.1,(ht.2.trans_le ab).trans rr.1⟩
      · change t∈(if s=0 then Set.Ioo l a else Set.Ioo b r) at ht
        rw [ite_eq_right hs] at ht
        exact ⟨(ll.1.trans_le ab).trans ht.1,ht.2⟩
    below := fun t h => by change t∈(if (0:Fin 2)=0 then Set.Ioo l a else _) at h; rw [ite_eq_left rfl] at h; rw [atSlot]; exact h.2
    above := fun t h => by change t∈(if (1:Fin 2)=0 then Set.Ioo l a else _) at h; rw [ite_eq_right (by decide)] at h; rw [atSlot]; exact h.1 }
  have inside (t : ι) (ht : t∈F) : t∈W.gap ↔ t∈Set.Icc a b := by
    constructor
    · intro h
      exact ⟨le_of_not_gt (fun z => (not_lt_of_ge h.1.le) (ll.2 t ht z)),
        le_of_not_gt (fun z => (not_lt_of_ge h.2.le) (rr.2 t ht z))⟩
    · intro h
      exact ⟨ll.1.trans_le h.1,h.2.trans_lt rr.1⟩
  refine ⟨W,atSlot a ain,atSlot b bin,fun t ht h x hx => (ll.2 t ht h).trans hx.1,
    fun t ht h x hx => hx.2.trans (rr.2 t ht h),inside,?_,?_⟩
  · exact fun t ht h => slot t (mem_filter.mpr ⟨ht,(inside t ht).mp h⟩)
  · exact fun t ht h => atSlot t _

private def pointedLabel (G : Subgroup (Equiv.Perm α)) {n : ℕ} (a : Fin n → α) (y : α)
    (b : Fin n → α) (z : α) : Prop :=
  MatchOrbit G ∅ (Sum.elim a (fun _ : Unit => y)) (Sum.elim b (fun _ : Unit => z))

private theorem point_same {n : ℕ} (a b : Fin n → α) (y : α) :
    pointedLabel G a y b y ↔ MatchOrbit G {y} a b := by
  constructor
  · rintro ⟨g,hg,_,move⟩
    exact ⟨g,hg,fun x hx => (mem_singleton.mp hx) ▸ move (Sum.inr ()),fun j => move (Sum.inl j)⟩
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|u)
    · exact move j
    · exact fix y (mem_singleton_self _)

private theorem point_move {n : ℕ} (a b : Fin n → α) (y z : α) (g : G) :
    pointedLabel G a y (g.val ∘ b) (g.val z) ↔ pointedLabel G a y b z := by
  have H : MatchOrbit G ∅ (Sum.elim b (fun _ : Unit => z)) (Sum.elim (g.val ∘ b) (fun _ : Unit => g.val z)) := by
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (k|u) <;> rfl
  exact ⟨fun h => h.trans H.symm,fun h => h.trans H⟩

/-- Fill the test's own moving coordinate, all crossed padding from the
opposite window, and the still-fixed exterior coordinates. -/
private theorem window_test_of_break (I : ι → α) (y : α) {F : Finset ι} {a b c d : ι}
    (L : FrameAt F a b) (R : FrameAt F c d) (D : Finset α)
    (named : ∀t∈F, t∉L.win.gap → t∉R.win.gap → I t ∈ D)
    {n : ℕ} (p q : Fin n ↪o ι) (i : Fin n) (pIn : ∀j, p j∈F) (pa : p i=a) (qb : q i=b)
    (same : ∀j, j ≠ i → p j=q j) (broken : ¬ MatchOrbit G {y} (I ∘ p) (I ∘ q)) :
    ∃ test : α → (Fin R.win.width → α) → α → Prop,
      (∀g : G, (∀x∈D,g.val x=x) → ∀x r z, test (g.val x) (g.val ∘ r) (g.val z) ↔ test x r z) ∧
      ¬ (test (I (L.win.center L.win.lo)) (I ∘ R.win.center) y ↔ test (I (L.win.center L.win.hi)) (I ∘ R.win.center) y) := by
  classical
  let fill (x : α) (r : Fin R.win.width → α) (j : Fin n) := if j=i then x else
    if h : p j∈R.win.gap then r (R.addr _ (pIn j) h) else I (p j)
  let test (x : α) (r : Fin R.win.width → α) (z : α) := pointedLabel G (I ∘ p) y (fill x r) z
  have outside (j : Fin n) (neq : j ≠ i) : p j ∉ L.win.gap := by
    intro h
    obtain ⟨hl,hr⟩ := (L.iff_inside _ (pIn j)).mp h
    rcases lt_or_gt_of_ne neq with h|h
    · exact (not_lt_of_ge hl) ((p.strictMono h).trans_eq pa)
    · exact (not_lt_of_ge hr) (qb ▸ same j neq ▸ q.strictMono h)
  refine ⟨test,?_,?_⟩
  · intro g fix x r z
    have H : fill (g.val x) (g.val ∘ r)=g.val ∘ fill x r := by
      funext j
      by_cases hi : j=i
      · simp only [fill,ite_eq_left hi,Function.comp_apply]
      · by_cases hw : p j∈R.win.gap
        · simp only [fill,ite_eq_right hi,dite_eq_left hw,Function.comp_apply]
        · simp only [fill,ite_eq_right hi,dite_eq_right hw,Function.comp_apply,fix _ (named _ (pIn j) (outside j hi) hw)]
    change pointedLabel G (I ∘ p) y (fill (g.val x) (g.val ∘ r)) (g.val z) ↔ pointedLabel G (I ∘ p) y (fill x r) z
    rw [H]
    exact point_move _ _ _ _ _
  · have fill_true (x : α) (j : Fin n) (hj : j≠i) : fill x (I ∘ R.win.center) j=I (p j) := by
      by_cases hw : p j∈R.win.gap
      · simp only [fill,ite_eq_right hj,dite_eq_left hw,Function.comp_apply,R.addr_eq]
      · simp only [fill,ite_eq_right hj,dite_eq_right hw]
    have pe : fill (I (L.win.center L.win.lo)) (I ∘ R.win.center)=I ∘ p := by
      funext j; by_cases eq : j=i
      · subst j; simp only [fill,ite_eq_left rfl,Function.comp_apply,L.first,pa]
      · exact fill_true _ _ eq
    have qe : fill (I (L.win.center L.win.hi)) (I ∘ R.win.center)=I ∘ q := by
      funext j; by_cases eq : j=i
      · subst j; simp only [fill,ite_eq_left rfl,Function.comp_apply,L.last,qb]
      · exact (fill_true _ _ eq).trans (congrArg I (same j eq))
    change ¬ (pointedLabel G _ y (fill _ _) y ↔ pointedLabel G _ y (fill _ _) y)
    rw [pe,qe,point_same,point_same]
    exact fun h => broken (h.mp (MatchOrbit.refl ..))

/-- The order type can be any endless dense linear order, not necessarily
the rationals. A genuine finite parameter-free indiscernible row with two
disjoint pointed-orbit change intervals yields an actual double-window
system on its original permutation domain. -/
theorem disjoint_bad_intervals_realize_windows [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (I : ι → α) (y : α) {a b c d : ι} (hA : BadSingletonInterval G I y a b)
    (hB : BadSingletonInterval G I y c d) (sep : b<c) : Nonempty (DoubleWindowSystem G I y) := by
  classical
  obtain ⟨ab,n,p,q,i,pa,qb,si,bi⟩ := hA
  obtain ⟨cd,k,r,s,j,rc,sd,sj,bj⟩ := hB
  obtain ⟨z,bz,zc⟩ := exists_between sep
  let F := insert z ((indexBlock p ∪ indexBlock q) ∪ (indexBlock r ∪ indexBlock s))
  have pIn (u) : p u ∈ F := mem_insert_of_mem (mem_union_left _ (mem_union_left _ (indexBlock_mem p u)))
  have qIn (u) : q u ∈ F := mem_insert_of_mem (mem_union_left _ (mem_union_right _ (indexBlock_mem q u)))
  have rIn (u) : r u ∈ F := mem_insert_of_mem (mem_union_right _ (mem_union_left _ (indexBlock_mem r u)))
  have sIn (u) : s u ∈ F := mem_insert_of_mem (mem_union_right _ (mem_union_right _ (indexBlock_mem s u)))
  let L := interval_frame F a b (pa ▸ pIn i) (qb ▸ qIn i) ab.le
  let R := interval_frame F c d (rc ▸ rIn j) (sd ▸ sIn j) cd.le
  have sepW : Disjoint L.win.gap R.win.gap := by
    apply Set.disjoint_left.mpr
    intro t ht hs
    exact (not_lt_of_ge (L.highPad z (mem_insert_self ..) bz t ht).le) (R.lowPad z (mem_insert_self ..) zc t hs)
  let X := F.filter (fun t => t∉L.win.gap ∧ t∉R.win.gap)
  let D := X.image I
  have named (t : ι) (ht : t∈F) (nL : t∉L.win.gap) (nR : t∉R.win.gap) : I t ∈ D :=
    mem_image_of_mem I (mem_filter.mpr ⟨ht,nL,nR⟩)
  have ext (x : α) (hx : x∈D) : ∃ t∉L.win.gap ∪ R.win.gap, I t=x := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨t,fun z => z.elim (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2,rfl⟩
  obtain ⟨A,ai,ah⟩ := window_test_of_break I y L R D named p q i pIn pa qb si bi
  obtain ⟨B,bi,bh⟩ := window_test_of_break I y R L D (fun t ht z w => named t ht w z) r s j rIn rc sd sj bj
  exact ⟨⟨L.win,R.win,sepW,D,ext,A,B,ai,bi,ah,bh⟩⟩

/-- Actual one-cut singleton profile, including the at-most-one exceptional
term and the full joint orbit profiles on the two sides. No model-theoretic
characterization, monadic NIP or abstract widening premise. -/
theorem finite_labelled_liminf_one_cut [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι → α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) : OneCutProfiles G I := by
  intro y
  apply one_exception_cut_of_intersecting_intervals
  intro a b c d hA hB sep
  exact growth (double_window_system_liminf_top G I y oligo ind
    (disjoint_bad_intervals_realize_windows I y hA hB sep).some)

#print axioms disjoint_bad_intervals_realize_windows
#print axioms finite_labelled_liminf_one_cut
end KiwiLean.R418

/-! Working with fixed finite parameter sets and finite-tuplified
indiscernible rows still counts the *original real singletons*. We use a
two-sorted action only as an intermediate encoding, never assume that the
growth bound survives on that larger point-and-tuple sort. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
abbrev PointTupleSort (α : Type*) (w : ℕ) := α ⊕ (Fin w → α)

def namedStabilizer (G : Subgroup (Equiv.Perm α)) (D : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := {g | g∈G ∧ ∀x∈D,g x=x}
  one_mem' := ⟨G.one_mem,by simp⟩
  mul_mem' {a b} h k := ⟨G.mul_mem h.1 k.1,fun x hx => by change a (b x)=x; rw [k.2 x hx,h.2 x hx]⟩
  inv_mem' {a} h := ⟨G.inv_mem h.1,fun x hx => by apply a.injective; change a (a.symm x)=a x; rw [Equiv.apply_symm_apply,h.2 x hx]⟩

def pointTuplePerm (w : ℕ) : Equiv.Perm α →* Equiv.Perm (PointTupleSort α w) where
  toFun g := Equiv.sumCongr g (Equiv.arrowCongr (Equiv.refl (Fin w)) g)
  map_one' := by ext x; rcases x with a|t <;> rfl
  map_mul' f g := by ext x; rcases x with a|t <;> rfl

def pointTupleAction (G : Subgroup (Equiv.Perm α)) (D : Finset α) (w : ℕ) :
    Subgroup (Equiv.Perm (PointTupleSort α w)) := (namedStabilizer G D).map (pointTuplePerm w)

private def inPoint (α : Type*) (w : ℕ) : α ↪ PointTupleSort α w := ⟨Sum.inl,Sum.inl_injective⟩
private noncomputable def tupleSupport (w : ℕ) (s : PointTupleSort α w) : Finset α := by
  classical
  exact Sum.elim (fun a => {a}) (fun t => univ.image t) s

theorem point_tuple_descend_for_chart (G : Subgroup (Equiv.Perm α)) (D : Finset α) (w : ℕ) (y : α) {m : ℕ}
    (T : RigidSquare (pointTupleAction G D w) (Sum.inl y) m) :
    ∃ S : RigidSquare G y m, S.anchors.card ≤ D.card+(w+1)*T.anchors.card := by
  classical
  apply rigid_square_coordinate_descent G (pointTupleAction G D w) (inPoint α w) D (tupleSupport w) (w+1) _ _ _ y T
  · intro s
    rcases s with a|t
    · simp [tupleSupport]
    · exact (card_image_le (s:=univ) (f:=t)).trans (by simp)
  · intro g fix
    let h : pointTupleAction G D w := ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,fix⟩,rfl⟩⟩
    refine ⟨h,fun _ => rfl,?_⟩
    rintro (a|t) localFix
    · exact congrArg Sum.inl (localFix a (mem_singleton_self _))
    · exact congrArg Sum.inr (funext fun j => localFix (t j) (mem_image_of_mem t (mem_univ j)))
  · intro h
    obtain ⟨f,hf,eq⟩ := h.property
    exact ⟨⟨f,hf.1⟩,fun x => by change h.val (Sum.inl x)=Sum.inl (f x); rw [←eq]; rfl⟩

/-- Literal finite-order indiscernibility of a sequence of real w-tuples,
over real finite parameters. -/
def TupleRowIndiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α) {w : ℕ}
    (I : ι → Fin w → α) : Prop :=
  ∀ n (p q : Fin n ↪o ι), ∃g : G, (∀x∈D,g.val x=x) ∧ ∀i j,g.val (I (p i) j)=I (q i) j

theorem tuple_row_indiscernible_lift (G : Subgroup (Equiv.Perm α)) (D : Finset α) {w : ℕ}
    (I : ι → Fin w → α) (ind : TupleRowIndiscernible G D I) :
    OrbitIndiscernibleOn (pointTupleAction G D w) (fun i => (Sum.inr (I i) : PointTupleSort α w)) Set.univ ∅ := by
  intro n p q _ _
  obtain ⟨g,fix,move⟩ := ind n p q
  exact ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,fix⟩,rfl⟩,by simp,fun i => congrArg Sum.inr (funext (move i))⟩

/-- Finite labelled liminf forbids two separated real-singleton changes
even for w-tuple rows and after naming arbitrary real constants D. -/
theorem finite_labelled_liminf_tuple_intervals_intersect [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (D : Finset α) {w : ℕ} (I : ι → Fin w → α) (ind : TupleRowIndiscernible G D I) (y : α)
    {a b c d : ι}
    (hA : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) a b)
    (hB : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) c d) : ¬ b<c := by
  intro sep
  let H := pointTupleAction G D w
  let J (i : ι) : PointTupleSort α w := .inr (I i)
  obtain ⟨W⟩ := disjoint_bad_intervals_realize_windows J (.inl y) hA hB sep
  apply growth
  apply rigid_squares_liminf_top G y oligo (D.card+(w+1)*W.fixed.card) ((w+1)*(W.L.width+W.R.width))
  intro m
  obtain ⟨T,ht⟩ := double_window_rigid_square H J (.inl y) (tuple_row_indiscernible_lift G D I ind) W m
  obtain ⟨S,hs⟩ := point_tuple_descend_for_chart G D w y T
  refine ⟨S,hs.trans ?_⟩
  calc D.card+(w+1)*T.anchors.card ≤ D.card+(w+1)*(W.fixed.card + m*(W.L.width+W.R.width)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
       _ = _ := by ring

#print axioms finite_labelled_liminf_tuple_intervals_intersect
end KiwiLean.R418
