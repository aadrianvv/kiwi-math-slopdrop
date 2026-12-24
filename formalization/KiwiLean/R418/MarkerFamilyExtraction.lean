import KiwiLean.R418.DiagonalMarkerData
import KiwiLean.R418.SingletonSwitches
import KiwiLean.R418.NamedTupleDenseStretch

/-! A true finite real word change on each of two separated blocks is
incompatible with the labelled growth bound. No density or tuple-sort
growth bound is required of the original order. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- Two ordered pairs of separated blocks on a row cannot both be broken
by the same additional real parameter over a fixed finite base. -/
theorem named_separated_word_obstruction [Infinite α] [Infinite ι] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (D : Finset α) (I : ι → α) (ind : OrbitIndiscernibleOn G I Set.univ D) (y : α)
    {k l : ℕ} (a b : Fin k ↪o ι) (c d : Fin l ↪o ι)
    (ab : ∀i,a i<b i) (cd : ∀j,c j<d j) (sep : ∀i j,b i<c j)
    (h : ¬MatchOrbit G (insert y D) (I ∘ a) (I ∘ b)) :
    MatchOrbit G (insert y D) (I ∘ c) (I ∘ d) := by
  classical
  let J (i : ι) (_ : Fin 1) := I i
  let H := pointTupleAction G D 1
  let K (i : ι) : PointTupleSort α 1 := .inr (J i)
  have hand {n : ℕ} (p q : Fin n ↪o ι)
      (hm : MatchOrbit H {Sum.inl y} (K ∘ p) (K ∘ q)) : MatchOrbit G (insert y D) (I ∘ p) (I ∘ q) := by
    obtain ⟨f,hf,fix,move⟩ := hm
    obtain ⟨g,hg,rfl⟩ := hf
    have fy : g y=y := Sum.inl_injective (fix (.inl y) (mem_singleton_self _))
    exact ⟨g,hg.1,fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ fy) (hg.2 x),
      fun i => congrFun (Sum.inr_injective (move i)) (0 : Fin 1)⟩
  have ji : TupleRowIndiscernible G D J := by
    intro n p q
    obtain ⟨g,hg,fix,move⟩ := ind n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    exact ⟨⟨g,hg⟩,fix,fun i _ => move i⟩
  obtain ⟨C,e,cover⟩ := one_exception_cut_of_intersecting_intervals (G:=H) K (.inl y)
    (fun _ _ _ _ hx hz => finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo growth D J ji y hx hz)
  have leftSize {n : ℕ} (p : Fin n ↪o ι) (hp : ∀j,p j∈C.L) : leftCount C.L p=n := by
    have hsub : ∀x∈indexBlock p,x∈C.L := fun _ hx => indexBlock_subset hp hx
    rw [leftCount,filter_true_of_mem hsub,indexBlock_card]
  have rightSize {n : ℕ} (p : Fin n ↪o ι) (hp : ∀j,p j∈C.R) : leftCount C.L p=0 := by
    have hsub : ∀x∈indexBlock p,x∉C.L := fun _ hx hL => Set.disjoint_left.mp C.separated hL (indexBlock_subset hp hx)
    rw [leftCount,filter_false_of_mem hsub]; rfl
  by_cases left : ∀i,b i∈C.L
  · have also (i) := C.lower (ab i).le (left i)
    exact (h (hand a b (C.same _ _ _ (fun j => Or.inl (also j)) (fun j => Or.inl (left j))
      ((leftSize a also).trans (leftSize b left).symm)))).elim
  · push Not at left
    obtain ⟨i,hi⟩ := left
    have after (u : ι) (hu : b i<u) : u∈C.R := by
      by_cases named : some (b i)=e
      · have out : some u≠e := by rw [←named]; exact fun h => hu.ne' (Option.some_inj.mp h)
        exact (cover u out).resolve_left (fun h => hi (C.lower hu.le h))
      · exact C.upper hu.le ((cover (b i) named).resolve_left hi)
    have hc (j) := after (c j) (sep i j)
    have hd (j) := after (d j) ((sep i j).trans (cd j))
    exact hand c d (C.same _ _ _ (fun j => Or.inr (hc j)) (fun j => Or.inr (hd j))
      ((rightSize c hc).trans (rightSize d hd).symm))

#print axioms named_separated_word_obstruction
end KiwiLean.R418

/-! Locating finitely many real markers in an endless row that is separately
indiscernible over b and c, but not over both. The defining test is saturated
over the named base F, so its c parameter may move later. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
private abbrev Stab (G : Subgroup (Equiv.Perm α)) (F : Finset α) := namedStabilizer G F

def TableTest (G : Subgroup (Equiv.Perm α)) (F : Finset α) (w : ℕ) :=
  {P : (Fin w → α) → α → α → Prop // ∀g : G, (∀x∈F,g.val x=x) → ∀r b c,
    P (g.val ∘ r) (g.val b) (g.val c) ↔ P r b c}

def MarkerTable [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α)
    {w : ℕ} (T : TableTest G F w) {κ : Type*} [LinearOrder κ]
    (row : κ → Fin w → α) (tag : κ → α) : Prop :=
  (∀j, TupleRowIndiscernible G (insert (tag j) F) row) ∧
  (∀i j, T.val (row i) (tag j) c ↔ i=j) ∧
  ∀d j r s, T.val (row r) (tag j) d → T.val (row s) (tag j) d → r=s

private def saturated (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) (r : Fin w → α) (x y : α) : Prop :=
  ∃f : Stab G F, f.val y=c ∧ P (f.val ∘ r) (f.val x)

private theorem saturated_inv (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) (g : G) (fix : ∀x∈F,g.val x=x) (r : Fin w → α) (x y : α) :
    saturated G F c P (g.val ∘ r) (g.val x) (g.val y) ↔ saturated G F c P r x y := by
  let h : Stab G F := ⟨g.val,g.property,fix⟩
  constructor
  · rintro ⟨f,fc,ok⟩; exact ⟨f*h,fc,ok⟩
  · rintro ⟨f,fc,ok⟩
    refine ⟨f*h⁻¹,?_,?_⟩
    · change f.val (g.val.symm (g.val y))=c; simpa only [Equiv.symm_apply_apply] using fc
    · change P (fun i => f.val (g.val.symm (g.val (r i)))) (f.val (g.val.symm (g.val x)))
      simpa only [Equiv.symm_apply_apply,Function.comp_def] using ok

private theorem saturated_base [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) (b c : α)
    (I : ι → α) (A : SingletonSwitches (Stab G (insert c F)) I b) (r : Fin A.width → α) (x : α) :
    saturated G F c A.test r x c ↔ A.test r x := by
  constructor
  · rintro ⟨f,fc,ok⟩
    let h : Stab G (insert c F) := ⟨f.val,f.property.1,fun a ha =>
      (mem_insert.mp ha).elim (fun eq => eq ▸ fc) (f.property.2 a)⟩
    exact (A.invariant h r x).mp ok
  · intro ok; exact ⟨1,rfl,ok⟩

private noncomputable def pairs (n k : ℕ) : (Fin n ×ₗ Fin k) ≃o Fin (n*k) :=
  (Fintype.orderIsoFinOfCardEq (Fin n ×ₗ Fin k) (by simp)).symm

private noncomputable def between {w : ℕ} (r : Fin (2*w)→α) (s : Fin 2) (t : Fin w) : α :=
  r (pairs 2 w (toLex (s,t)))

private def switchTest (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) : TableTest G F (2*w) :=
  ⟨fun r b y => ¬(saturated G F c P (between r 0) b y ↔ saturated G F c P (between r 1) b y),
   fun g fix r b y => by
     change (¬(saturated G F c P (g.val ∘ between r 0) (g.val b) (g.val y) ↔
       saturated G F c P (g.val ∘ between r 1) (g.val b) (g.val y))) ↔ _
     rw [saturated_inv G F c P g fix,saturated_inv G F c P g fix]⟩

private theorem transport_named_insert [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {b : α} {I : ι → α} (g : G) (base : ∀x∈F,g.val x=x) (hi : OrbitIndiscernibleOn G I Set.univ (insert b F)) :
    OrbitIndiscernibleOn G (g.val ∘ I) Set.univ (insert (g.val b) F) := by
  intro n p q hp hq
  obtain ⟨f,hf,fix,move⟩ := hi n p q hp hq
  refine ⟨g.val*f*g.val⁻¹,G.mul_mem (G.mul_mem g.property hf) (G.inv_mem g.property),?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · change g.val (f (g.val.symm (g.val b)))=g.val b
      rw [Equiv.symm_apply_apply,fix b (mem_insert_self ..)]
    · have h := base x hx
      have ih : g.val.symm x=x := (g.val.symm_apply_eq).mpr h.symm
      change g.val (f (g.val.symm x))=x
      rw [ih,fix x (mem_insert_of_mem hx),h]
  · intro i
    change g.val (f (g.val.symm (g.val (I (p i)))))=g.val (I (q i))
    rw [Equiv.symm_apply_apply]; exact congrArg g.val (move i)

private noncomputable def layout {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) :
    (Fin n ×ₗ Fin (2*w)) ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun u : Fin n ×ₗ Fin (2*w) =>
    let t := ofLex ((pairs 2 w).symm (ofLex u).2)
    E (toLex (pairs n 2 (toLex ((ofLex u).1,t.1)),t.2))) by
    intro a b hab
    apply E.strictMono
    rcases Prod.Lex.lt_iff.mp hab with h|⟨eq,h⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))))
    · rcases Prod.Lex.lt_iff.mp ((pairs 2 w).symm.strictMono h) with hs|⟨he,hr⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨eq,hs⟩))))
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg (pairs n 2) (congrArg toLex (Prod.ext eq he)),hr⟩))

private noncomputable def slab {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i : Fin n) (s : Fin 2) : Fin w ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun t => E (toLex (pairs n 2 (toLex (i,s)),t))) from
    fun _ _ h => E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)))

private theorem parts_layout {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i : Fin n) (s : Fin 2) (t : Fin w) :
    layout E (toLex (i,pairs 2 w (toLex (s,t))))=slab E i s t := by
  change E (toLex (pairs n 2 (toLex (i,(ofLex ((pairs 2 w).symm ((pairs 2 w) _))).1)),
    (ofLex ((pairs 2 w).symm ((pairs 2 w) _))).2))=_
  rw [OrderIso.symm_apply_apply]; rfl

private theorem slab_lt {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i j : Fin n) (s t : Fin 2)
    (h : i<j ∨ i=j ∧ s<t) (x y : Fin w) : slab E i s x<slab E j t y :=
  E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr h))))

private theorem block_row_indisc {G : Subgroup (Equiv.Perm α)} {F : Finset α} (I : ι → α)
    (ind : OrbitIndiscernibleOn G I Set.univ F) {n w : ℕ} (E : (Fin n ×ₗ Fin w) ↪o ι) :
    TupleRowIndiscernible G F (fun i t => I (E (toLex (i,t)))) := by
  intro k p q
  let lift (u : Fin k ↪o Fin n) : (Fin k ×ₗ Fin w) ↪o ι := .ofStrictMono _
    (show StrictMono (fun a : Fin k ×ₗ Fin w => E (toLex (u (ofLex a).1,(ofLex a).2))) from
      fun _ _ h => E.strictMono (Prod.Lex.toLex_lt_toLex.mpr ((Prod.Lex.lt_iff.mp h).imp
        (fun h => u.strictMono h) (fun h => ⟨congrArg u h.1,h.2⟩))))
  obtain ⟨g,hg,fix,move⟩ := indisc_finite_order_transport ind (lift p) (lift q) (lift p).injective
    (fun _ _ h => (lift q).strictMono ((lift p).lt_iff_lt.mp h))
  exact ⟨⟨g,hg⟩,fix,fun i t => move (toLex (i,t))⟩

/-- A single ternary F-invariant test admits finite tables of unbounded
length, including uniqueness for arbitrary new singleton parameters.
All vertices and shifts are realized in the given permutation action. -/
theorem finite_markers_of_nontrivial_pair [DecidableEq α] [Infinite α]
    [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (F : Finset α) (b c : α) (I : ι → α)
    (ib : OrbitIndiscernibleOn G I Set.univ (insert b F))
    (ic : OrbitIndiscernibleOn G I Set.univ (insert c F))
    (bad : ¬OrbitIndiscernibleOn G I Set.univ (insert b (insert c F))) :
    ∃ (w : ℕ) (T : TableTest G F w), ∀n, ∃ (row : Fin n → Fin w → α) (tag : Fin n → α), MarkerTable G F c T row tag := by
  classical
  let H := Stab G (insert c F)
  have no : ¬OrbitIndiscernibleOn H I Set.univ {b} := by
    intro hi; apply bad; intro n p q hp hq
    obtain ⟨g,hg,fix,move⟩ := hi n p q hp hq
    exact ⟨g,hg.1,fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ fix b (mem_singleton_self _)) (hg.2 x),move⟩
  obtain ⟨A⟩ := singleton_switches_of_break I b no
  let w := A.width
  let T := switchTest G F c A.test
  refine ⟨2*w,T,?_⟩
  intro n
  let E := (nonempty_orderEmbedding_of_finite_infinite (Fin (n*2) ×ₗ Fin w) ι).some
  let special (j : Fin n) := pairs n 2 (toLex (j,0))
  choose src mark using (fun j : Fin n => A.positions (n*2) (special j))
  have trans (j : Fin n) := indisc_finite_order_transport ic (src j) E (src j).injective
    (fun _ _ h => E.strictMono ((src j).lt_iff_lt.mp h))
  choose g hg fix mv using trans
  let tag (j : Fin n) := g j b
  let row (i : Fin n) (u : Fin (2*w)) := I (layout E (toLex (i,u)))
  have read (j i : Fin n) (s : Fin 2) : between (row i) s=(g j ∘ I) ∘ slab (src j) i s := by
    funext t
    change I (layout E (toLex (i,pairs 2 w (toLex (s,t))))) = g j (I (slab (src j) i s t))
    rw [parts_layout]; exact (mv j (toLex (pairs n 2 (toLex (i,s)),t))).symm
  have namedG (j : Fin n) : g j∈H := ⟨hg j,fix j⟩
  have diagRead (j i : Fin n) (s : Fin 2) :
      saturated G F c A.test (between (row i) s) (tag j) c ↔ pairs n 2 (toLex (i,s))=special j := by
    rw [saturated_base G F b c I A,read j i s]
    exact (A.invariant ⟨g j,namedG j⟩ _ b).trans (mark j _)
  have locality (j : Fin n) : OrbitIndiscernibleOn G (g j ∘ I) Set.univ (insert (tag j) F) :=
    transport_named_insert ⟨g j,hg j⟩ (fun x hx => fix j x (mem_insert_of_mem hx)) ib
  have assemble (j i : Fin n) (u : Fin (2*w)) :
      row i u = (g j ∘ I) (layout (src j) (toLex (i,u))) := by
    let v := (pairs 2 w).symm u
    have hu : pairs 2 w v=u := (pairs 2 w).apply_symm_apply _
    change I (layout E (toLex (i,u)))=(g j ∘ I) (layout (src j) (toLex (i,u)))
    rw [←hu]
    change I (layout E (toLex (i,pairs 2 w (toLex ((ofLex v).1,(ofLex v).2))))) = (g j ∘ I) (layout (src j) (toLex (i,pairs 2 w (toLex ((ofLex v).1,(ofLex v).2)))))
    rw [parts_layout,parts_layout]
    exact (mv j (toLex (pairs n 2 (toLex (i,(ofLex v).1)),(ofLex v).2))).symm
  refine ⟨row,tag,?_,?_,?_⟩
  · intro j
    have eq : row = fun i u => (g j ∘ I) (layout (src j) (toLex (i,u))) := funext (fun i => funext (assemble j i))
    rw [eq]; exact block_row_indisc _ (locality j) _
  · intro i j
    change (¬(saturated G F c A.test (between (row i) 0) (tag j) c ↔ saturated G F c A.test (between (row i) 1) (tag j) c)) ↔ i=j
    rw [diagRead,diagRead]
    have zero : pairs n 2 (toLex (i,0))=special j ↔ i=j := by
      exact ⟨fun eq => congrArg (fun z => (ofLex z).1) ((pairs n 2).injective eq),fun eq => eq ▸ rfl⟩
    have one : pairs n 2 (toLex (i,1))≠special j := fun eq =>
      (by decide : (1 : Fin 2)≠0) (congrArg (fun z => (ofLex z).2) ((pairs n 2).injective eq))
    tauto
  · intro y j r s hr hs
    have forbid (r s : Fin n) (lt : r<s) (ar : T.val (row r) (tag j) y) (as' : T.val (row s) (tag j) y) : False := by
      have breakAt (i : Fin n) (active : T.val (row i) (tag j) y) :
          ¬MatchOrbit G (insert y (insert (tag j) F))
            ((g j ∘ I) ∘ slab (src j) i 0) ((g j ∘ I) ∘ slab (src j) i 1) := by
        rintro ⟨h,hh,fh,mh⟩
        apply active
        have eq : h ∘ between (row i) 0 = between (row i) 1 := by rw [read j i 0,read j i 1]; exact funext mh
        have move := saturated_inv G F c A.test ⟨h,hh⟩ (fun x hx => fh x (mem_insert_of_mem (mem_insert_of_mem hx))) (between (row i) 0) (tag j) y
        change saturated G F c A.test (h ∘ between (row i) 0) (h (tag j)) (h y) ↔ _ at move
        rw [eq,fh (tag j) (mem_insert_of_mem (mem_insert_self ..)),fh y (mem_insert_self ..)] at move
        exact move.symm
      exact breakAt s as' (named_separated_word_obstruction G oligo growth _ _ (locality j) y _ _ _ _
        (fun t => slab_lt _ _ _ 0 1 (Or.inr ⟨rfl,by decide⟩) t t)
        (fun t => slab_lt _ _ _ 0 1 (Or.inr ⟨rfl,by decide⟩) t t)
        (fun t u => slab_lt _ _ _ 1 0 (Or.inl lt) t u) (breakAt r ar))
    exact le_antisymm (le_of_not_gt (fun lt => forbid s r lt hs hr)) (le_of_not_gt (fun lt => forbid r s lt hr hs))

#print axioms finite_markers_of_nontrivial_pair
end KiwiLean.R418

/-! Corrected endless triviality: the extraction half. A genuine failure
of finite named indiscernibility produces the diagonal-marker family in
the original permutation action, without any saturation hypothesis. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
private theorem table_conjugate [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α)
    (c : α) {w : ℕ} (T : TableTest G F w) {κ : Type*} [LinearOrder κ]
    (r r' : κ→Fin w→α) (t t' : κ→α) (g : G) (fix : ∀x∈insert c F,g.val x=x)
    (rows : ∀i j,g.val (r i j)=r' i j) (tags : ∀i,g.val (t i)=t' i)
    (ok : MarkerTable G F c T r t) : MarkerTable G F c T r' t' := by
  have fixF (x) (hx : x∈F) := fix x (mem_insert_of_mem hx)
  have read (i j : κ) (z : α) : T.val (r' i) (t' j) (g.val z) ↔ T.val (r i) (t j) z := by
    have e : g.val∘r i=r' i := funext (rows i)
    rw [←e,←tags]; exact T.property g fixF _ _ _
  refine ⟨?_,?_,?_⟩
  · intro j n p q
    obtain ⟨f,ff,mv⟩ := ok.1 j n p q
    refine ⟨g*f*g⁻¹,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · change g.val (f.val (g.val.symm (t' j)))=t' j
        rw [←tags,Equiv.symm_apply_apply,ff (t j) (mem_insert_self ..)]
      · have fst := fixF x hx
        have ih : g.val.symm x=x := (g.val.symm_apply_eq).mpr fst.symm
        change g.val (f.val (g.val.symm x))=x
        rw [ih,ff x (mem_insert_of_mem hx),fst]
    · intro i u
      change g.val (f.val (g.val.symm (r' (p i) u)))=r' (q i) u
      rw [←rows,Equiv.symm_apply_apply,mv i u,rows]
  · intro i j
    have hc := read i j c
    rw [fix c (mem_insert_self ..)] at hc
    exact hc.trans (ok.2.1 i j)
  · intro z j i k ai ak
    have fi := read i j (g.val.symm z); have fk := read k j (g.val.symm z)
    rw [Equiv.apply_symm_apply] at fi fk
    exact ok.2.2 _ j i k (fi.mp ai) (fk.mp ak)

private theorem table_pull [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {c : α} {w : ℕ} {T : TableTest G F w} {κ δ : Type*} [LinearOrder κ] [LinearOrder δ]
    (r : κ→Fin w→α) (t : κ→α) (f : δ ↪o κ) (ok : MarkerTable G F c T r t) :
    MarkerTable G F c T (r∘f) (t∘f) :=
  ⟨fun j n p q => ok.1 (f j) n (p.trans f) (q.trans f),
   fun i j => (ok.2.1 (f i) (f j)).trans f.injective.eq_iff,
   fun z j i k ai ak => f.injective (ok.2.2 z (f j) (f i) (f k) ai ak)⟩

private noncomputable def rankAt {κ : Type*} [LinearOrder κ] (S : Finset κ) (x : κ) (h : x∈S) :
    Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x,h⟩

private theorem read_rankAt {κ : Type*} [LinearOrder κ] (S : Finset κ) (x : κ) (h : x∈S) :
    S.orderEmbOfFin rfl (rankAt S x h)=x :=
  congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x,h⟩)

private theorem realize_table [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {c : α} {w : ℕ} {T : TableTest G F w} (r : ℤ→Fin w→α) (t : ℤ→α)
    (all : ∀(S : Finset ℤ),MarkerTable G F c T (r ∘ S.orderEmbOfFin rfl) (t ∘ S.orderEmbOfFin rfl)) :
    MarkerTable G F c T r t := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro j n p q
    let S := insert j (indexBlock p ∪ indexBlock q)
    have hp (i) : p i∈S := mem_insert_of_mem (mem_union_left _ (indexBlock_mem p i))
    have hq (i) : q i∈S := mem_insert_of_mem (mem_union_right _ (indexBlock_mem q i))
    let l : Fin n ↪o Fin S.card := .ofStrictMono (fun i => rankAt S (p i) (hp i))
      (fun i j h => (S.orderIsoOfFin rfl).symm.strictMono (show (⟨p i,hp i⟩ : S)<⟨p j,hp j⟩ from p.strictMono h))
    let u : Fin n ↪o Fin S.card := .ofStrictMono (fun i => rankAt S (q i) (hq i))
      (fun i j h => (S.orderIsoOfFin rfl).symm.strictMono (show (⟨q i,hq i⟩ : S)<⟨q j,hq j⟩ from q.strictMono h))
    have ok := (all S).1 (rankAt S j (mem_insert_self ..)) n l u
    have lo (i : Fin n) : S.orderEmbOfFin rfl (l i)=p i := read_rankAt .. 
    have up (i : Fin n) : S.orderEmbOfFin rfl (u i)=q i := read_rankAt ..
    simpa only [Function.comp_apply,read_rankAt,lo,up] using ok
  · intro i j
    let S : Finset ℤ := {i,j}
    have hi : i∈S := by simp [S]
    have hj : j∈S := by simp [S]
    have reflRank : rankAt S i hi=rankAt S j hj ↔ i=j := by
      exact ⟨fun h => (read_rankAt S i hi).symm.trans ((congrArg (S.orderEmbOfFin rfl) h).trans (read_rankAt S j hj)),
        fun h => by subst j; rfl⟩
    simpa only [Function.comp_apply,read_rankAt,reflRank] using (all S).2.1 (rankAt S i hi) (rankAt S j hj)
  · intro z j i k hi hk
    let S : Finset ℤ := {j,i,k}
    have pj : j∈S := by simp [S]
    have pi : i∈S := by simp [S]
    have pk : k∈S := by simp [S]
    have h := (all S).2.2 z (rankAt S j pj) (rankAt S i pi) (rankAt S k pk)
    simp only [Function.comp_apply,read_rankAt] at h
    exact (read_rankAt S i pi).symm.trans ((congrArg (S.orderEmbOfFin rfl) (h hi hk)).trans (read_rankAt S k pk))

/-- The diagonal-marker family with a genuinely integer-indiscernible joint
row, using finite hereditary orbit EM only on its finite real entries. -/
theorem marker_family_of_tables [DecidableEq α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n)) (F : Finset α) (c : α)
    {w : ℕ} (T : TableTest G F w)
    (ex : ∀n,∃ (r : Fin n→Fin w→α) (t : Fin n→α), MarkerTable G F c T r t) :
    Nonempty (DiagonalMarkerFamily G F) := by
  classical
  let row {κ : Type} (v : κ→Fin (w+1)→α) (i : κ) : Fin w→α := Fin.init (v i)
  let tag {κ : Type} (v : κ→Fin (w+1)→α) (i : κ) := v i (Fin.last w)
  let P (n : ℕ) (v : Fin n→Fin (w+1)→α) := MarkerTable G F c T (row v) (tag v)
  have inv (n) (v v' : Fin n→Fin (w+1)→α) (g : G) (fix : ∀x∈insert c F,g.val x=x)
      (move : ∀i j,g.val (v i j)=v' i j) : P n v ↔ P n v' := by
    constructor
    · exact table_conjugate G F c T _ _ _ _ g fix (fun i j => move i j.castSucc) (fun i => move i (Fin.last w))
    · have fi : ∀x∈insert c F,g.val.symm x=x := fun x hx => (g.val.symm_apply_eq).mpr (fix x hx).symm
      have mi (i j) : g.val.symm (v' i j)=v i j := (g.val.symm_apply_eq).mpr (move i j).symm
      exact table_conjugate G F c T _ _ _ _ g⁻¹ fi (fun i j => mi i j.castSucc) (fun i => mi i (Fin.last w))
  obtain ⟨v,ind,all⟩ := hereditary_tuple_row_em G oligo (insert c F) (w+1) P inv
    (fun _ _ x e h => table_pull (row x) (tag x) e h) (by
      intro n; obtain ⟨r,t,h⟩ := ex n
      refine ⟨fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i),?_⟩
      change MarkerTable G F c T (fun i => Fin.init (Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i))) (fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i) (Fin.last w))
      simpa only [Fin.init_snoc,Fin.snoc_last] using h)
  let r (i : ℤ) := Fin.init (v i)
  let t (i : ℤ) := v i (Fin.last w)
  have tab : MarkerTable G F c T r t := realize_table r t (fun S => all S.card (S.orderEmbOfFin rfl))
  have ep : (fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i))=v := funext (fun i => Fin.snoc_init_self (v i))
  exact ⟨⟨w,r,t,c,T.val,T.property,ep.symm ▸ ind,tab.1,tab.2.1,tab.2.2⟩⟩

private theorem subtype_row {G : Subgroup (Equiv.Perm α)} {I : ι→α} {S : Set ι} {D : Finset α} :
    OrbitIndiscernibleOn G (I ∘ (Subtype.val : S→ι)) Set.univ D ↔ OrbitIndiscernibleOn G I S D := by
  constructor
  · intro h n p q hp hq
    let a : Fin n ↪o S := .ofStrictMono _ (show StrictMono (fun i => (⟨p i,hp i⟩ : S)) from fun _ _ H => p.strictMono H)
    let b : Fin n ↪o S := .ofStrictMono _ (show StrictMono (fun i => (⟨q i,hq i⟩ : S)) from fun _ _ H => q.strictMono H)
    exact h n a b (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  · intro h n p q _ _
    let v := OrderEmbedding.subtype (· ∈ S)
    exact h n (p.trans v) (q.trans v) (fun i => (p i).property) (fun i => (q i).property)

/-- The finite parameter set is reduced by strong induction on its cardinal.
No nontriviality for empty or singleton parameter sets is smuggled in. -/
theorem nontrivial_endless_gives_diagonal [DecidableEq α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) (bad : ¬EndlessTrivial G I) :
    ∃F : Finset α, Nonempty (DiagonalMarkerFamily G F) := by
  classical
  by_contra no
  apply bad
  intro S hs D hD
  let : Nonempty S := hs.1.to_subtype
  let : NoMinOrder S := ⟨fun t => by obtain ⟨j,hj,hjt⟩ := (hs.2 _ t.property).1; exact ⟨⟨j,hj⟩,hjt⟩⟩
  let : NoMaxOrder S := ⟨fun t => by obtain ⟨j,hj,htj⟩ := (hs.2 _ t.property).2; exact ⟨⟨j,hj⟩,htj⟩⟩
  let J := I ∘ (Subtype.val : S→ι)
  have empty : OrbitIndiscernibleOn G J Set.univ ∅ :=
    subtype_row.mpr (fun n p q _ _ => ind n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _))
  apply subtype_row.mp
  suffices all : ∀N (E : Finset α), E.card=N → E⊆D → OrbitIndiscernibleOn G J Set.univ E by exact all _ D rfl (Subset.rfl)
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro E hn hE
    by_cases small : E.card≤1
    · rcases E.eq_empty_or_nonempty with rfl|⟨b,hb⟩
      · exact empty
      · have eq : E={b} := Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by simpa using small) |>.symm
        rw [eq]; exact subtype_row.mpr (hD b (hE hb))
    · obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp (by omega : 1<E.card)
      let F := (E.erase b).erase c
      have fb : insert b F=E.erase c := by
        dsimp only [F]; rw [Finset.erase_right_comm,insert_erase (mem_erase.mpr ⟨bc,hb⟩)]
      have fc : insert c F=E.erase b := insert_erase (mem_erase.mpr ⟨bc.symm,hc⟩)
      have fbc : insert b (insert c F)=E := by rw [fc,insert_erase hb]
      have ib : OrbitIndiscernibleOn G J Set.univ (insert b F) := by
        rw [fb]; exact ih _ (by have := card_erase_lt_of_mem hc; omega) _ rfl ((erase_subset ..).trans hE)
      have ic : OrbitIndiscernibleOn G J Set.univ (insert c F) := by
        rw [fc]; exact ih _ (by have := card_erase_lt_of_mem hb; omega) _ rfl ((erase_subset ..).trans hE)
      by_contra broken
      obtain ⟨w,T,ex⟩ := finite_markers_of_nontrivial_pair G oligo growth F b c J ib ic (fbc.symm ▸ broken)
      exact no ⟨F,marker_family_of_tables G oligo F c T ex⟩

#print axioms marker_family_of_tables
#print axioms nontrivial_endless_gives_diagonal
end KiwiLean.R418
