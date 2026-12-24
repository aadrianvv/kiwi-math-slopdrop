import KiwiLean.P25a.PairCoding

/-! R407. The simultaneous neutral wings of R418/SingletonCut yield
exact coding. The two tests of the endpoints distinguish the row and
the column separately with the opposite anchor block held fixed. The
dense chart construction of R418/NamedTupleDenseStretch then applies
to an arbitrary infinite index order. -/

namespace KiwiLean.P25a.NoPairCoding
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α β κ ι : Type*} [LinearOrder ι] [LinearOrder κ]
    {G : GroupOn α} {Y : Set α}

theorem windows (h : NoPairCoding G Y) {I : ι → α} {y : α}
    (real : ∀ g : G, g.val y ∈ Y) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (W : DoubleWindowSystem G I y) : False := by
  let test (a : Fin W.L.width → α) (b : Fin W.R.width → α) (z : α) :=
    (¬ (W.leftTest (a W.L.lo) b z ↔ W.leftTest (a W.L.hi) b z)) ∧
    (¬ (W.rightTest (b W.R.lo) a z ↔ W.rightTest (b W.R.hi) a z))
  apply h W.fixed test
  · intro g fg a b z
    exact and_congr
      (not_congr (iff_congr (W.leftInv g fg (a W.L.lo) b z)
        (W.leftInv g fg (a W.L.hi) b z)))
      (not_congr (iff_congr (W.rightInv g fg (b W.R.lo) a z)
        (W.rightInv g fg (b W.R.hi) a z)))
  intro m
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
  refine ⟨a,b,cell,fun z => real (g z.1 z.2),fun i j z => ?_⟩
  exact ⟨fun ok => (separate (i,j) z ok).symm,fun eq => eq.symm ▸ detect (i,j)⟩

private theorem dense_chart [Infinite β] [Infinite κ] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n)) (src : κ → β) (ind : OrbitIndiscernibleOn H src Set.univ ∅)
    (F : Finset κ) :
    ∃ (J : ℚ → β) (e : F ↪o ℚ), OrbitIndiscernibleOn H J Set.univ ∅ ∧ ∀t : F, J (e t)=src t.val := by
  classical
  obtain ⟨f,hf,copy⟩ := dense_copy_of_orbit_indiscernible H ∅ oligo src ind
  let e := (nonempty_orderEmbedding_of_finite_infinite F ℚ).some
  let o := F.orderIsoOfFin rfl
  obtain ⟨g,hg,_,hm⟩ := copy F.card (o.toOrderEmbedding.trans e) (F.orderEmbOfFin rfl)
  let J := g ∘ f
  refine ⟨J,e,?_,?_⟩
  · intro n p q hp hq
    obtain ⟨s,hs,_,sm⟩ := hf _ p q hp hq
    refine ⟨g*s*g⁻¹,H.mul_mem (H.mul_mem hg hs) (H.inv_mem hg),by simp,?_⟩
    intro k
    change g (s (g.symm (g (f (p k)))))=g (f (q k))
    rw [Equiv.symm_apply_apply]
    exact congrArg g (sm k)
  · intro t
    have h := hm (o.symm t)
    change g (f (e (o (o.symm t))))=src (o (o.symm t)).val at h
    change g (f (e t))=src t.val
    simpa only [o.apply_symm_apply] using h

/-- Transporting a finite witness to a dense chart requires alignment
only on the finitely many actual tuple positions. The singleton used
as a parameter is not moved. -/
private theorem bad_on_chart (H : Subgroup (Equiv.Perm β)) (src : κ → β) (y : β) {F : Finset κ}
    (J : ℚ → β) (e : F ↪o ℚ) (align : ∀s : F,J (e s)=src s.val)
    {n : ℕ} (p q : Fin n ↪o κ) (i : Fin n) (ha : ∀j,p j∈F) (hb : ∀j,q j∈F)
    (lt : p i<q i) (other : ∀j,j≠i→p j=q j) (broken : ¬ MatchOrbit H {y} (src ∘ p) (src ∘ q)) :
    BadSingletonInterval H J y (e ⟨p i,ha i⟩) (e ⟨q i,hb i⟩) := by
  let a : Fin n ↪o F := .ofStrictMono (fun j => ⟨p j,ha j⟩) (fun _ _ h => p.strictMono h)
  let b : Fin n ↪o F := .ofStrictMono (fun j => ⟨q j,hb j⟩) (fun _ _ h => q.strictMono h)
  refine ⟨e.strictMono lt,n,a.trans e,b.trans e,i,rfl,rfl,?_,?_⟩
  · intro j ne; exact congrArg e (Subtype.ext (other j ne))
  · have A : J ∘ (a.trans e)=src ∘ p := funext (fun j => align (a j))
    have B : J ∘ (b.trans e)=src ∘ q := funext (fun j => align (b j))
    rwa [A,B]

theorem intersect [Infinite α] [Infinite κ]
    (h : NoPairCoding G Set.univ) (oligo : ∀n, Finite (TupleOrbits G α n))
    (D : Finset α) {w : ℕ} (I : κ → Fin w → α) (ind : TupleRowIndiscernible G D I) (y : α)
    {a b c d : κ} (hA : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) a b)
    (hB : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) c d) : ¬ b<c := by
  classical
  intro sep
  let H := pointTupleAction G D w
  let src (i : κ) : PointTupleSort α w := .inr (I i)
  have H0 := tuple_row_indiscernible_lift G D I ind
  obtain ⟨ab,n,p,q,i,rfl,rfl,pq,hpq⟩ := hA
  obtain ⟨cd,k,r,s,j,rfl,rfl,rs,hrs⟩ := hB
  let F := (indexBlock p ∪ indexBlock q) ∪ (indexBlock r ∪ indexBlock s)
  have pIn (u) : p u ∈ F := mem_union_left _ (mem_union_left _ (indexBlock_mem p u))
  have qIn (u) : q u ∈ F := mem_union_left _ (mem_union_right _ (indexBlock_mem q u))
  have rIn (u) : r u ∈ F := mem_union_right _ (mem_union_left _ (indexBlock_mem r u))
  have sIn (u) : s u ∈ F := mem_union_right _ (mem_union_right _ (indexBlock_mem s u))
  obtain ⟨J,e,ji,je⟩ := dense_chart H (tuple_sort_oligomorphic G oligo D w) src H0 F
  have A := bad_on_chart H src (.inl y) J e je p q i pIn qIn ab pq hpq
  have B := bad_on_chart H src (.inl y) J e je r s j rIn sIn cd rs hrs
  obtain ⟨W⟩ := disjoint_bad_intervals_realize_windows J (.inl y) A B (e.strictMono sep)
  refine windows (h.lift D w) ?_ ji W
  intro g
  obtain ⟨a,_,eq⟩ := g.property
  exact ⟨a y,by rw [← eq]; rfl⟩

#print axioms intersect
end KiwiLean.P25a.NoPairCoding
