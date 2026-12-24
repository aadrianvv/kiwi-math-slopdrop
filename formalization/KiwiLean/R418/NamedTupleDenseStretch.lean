import KiwiLean.R418.SingletonCut
import KiwiLean.R418.DenseIndiscernibleCopy
/-! Stretch finite marked configurations to a genuinely dense row without
moving named constants or relying on a global automorphism of the index
order. Oligomorphy (not finite growth) on the point/tuple diagram sort is
proved by flattening orbits over the finite real named parameters. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β κ : Type*} [LinearOrder κ]

theorem tuple_sort_oligomorphic [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n, Finite (TupleOrbits G α n)) (D : Finset α) (w n : ℕ) :
    Finite (TupleOrbits (pointTupleAction G D w) (PointTupleSort α w) n) := by
  classical
  let H := pointTupleAction G D w
  let X := TupleOrbits H (PointTupleSort α w) n
  let names (t : D) : α := t.val
  let flat (s : PointTupleSort α w) (j : Fin (w+1)) : α := Sum.elim (fun a _ => a)
    (fun t => Fin.cases (Classical.arbitrary α) t) s j
  let tag (s : PointTupleSort α w) := Sum.elim (fun _ => true) (fun _ => false) s
  let slot (s : Fin n ↪ PointTupleSort α w) (k : Fin n × Fin (w+1)) := flat (s k.1) k.2
  let N := namedTupleSetoid G names (Fin n × Fin (w+1))
  let : Finite (Quotient N) := finite_named_orbits G names _ oligo
  let key (o : X) : (Fin n → Bool) × Quotient N := (tag ∘ o.out,Quotient.mk _ (slot o.out))
  apply Finite.of_injective key
  intro u v eq
  have tags : tag ∘ u.out = tag ∘ v.out := congrArg Prod.fst eq
  obtain ⟨g,hg,fix,move⟩ := Quotient.exact (show Quotient.mk N (slot u.out)=Quotient.mk N (slot v.out) from congrArg Prod.snd eq)
  have fD : ∀x∈D,g x=x := fun x hx => fix x (mem_image_of_mem names (mem_univ (⟨x,hx⟩ : D)))
  let h : H := ⟨pointTuplePerm w g,⟨g,⟨hg,fD⟩,rfl⟩⟩
  have transport (i : Fin n) : h.val (u.out i)=v.out i := by
    have same := congrFun tags i
    change tag (u.out i)=tag (v.out i) at same
    have mv (k : Fin (w+1)) : g (flat (u.out i) k)=flat (v.out i) k := move (i,k)
    rcases hu : u.out i with a|t <;> rcases hv : v.out i with b|s <;> rw [hu,hv] at same mv
    · exact congrArg Sum.inl (mv 0)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (funext fun j => mv j.succ)
  have orbit : Quotient.mk (MulAction.orbitRel H (Fin n ↪ PointTupleSort α w)) v.out=Quotient.mk _ u.out :=
    Quotient.sound ⟨h,Function.Embedding.ext (fun i => transport i)⟩
  exact ((v.out_eq.symm.trans orbit).trans u.out_eq).symm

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

/-- The dense index hypothesis is not needed: stretch the *two finite
bad-interval witnesses*, not necessarily all original parameters or a
complete model, then use the real-singleton obstruction. -/
theorem finite_labelled_liminf_tuple_intervals_intersect_any_order [Infinite α] [Infinite κ]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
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
  apply growth
  apply rigid_squares_liminf_top G y oligo (D.card+(w+1)*W.fixed.card) ((w+1)*(W.L.width+W.R.width))
  intro m
  obtain ⟨T,ht⟩ := double_window_rigid_square H J (.inl y) ji W m
  obtain ⟨S,hs⟩ := point_tuple_descend_for_chart G D w y T
  refine ⟨S,hs.trans ?_⟩
  calc D.card+(w+1)*T.anchors.card ≤ D.card+(w+1)*(W.fixed.card + m*(W.L.width+W.R.width)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
       _ = _ := by ring

#print axioms finite_labelled_liminf_tuple_intervals_intersect_any_order
end KiwiLean.R418

/-! Any actual arbitrarily long finite hereditary table of fixed width
has an integer-indexed order-indiscernible realization retaining every
one of its finite constraints. Fixed named real points are permitted.
This is a finite Ramsey + finite orbit König construction, not a monster
model or a primitive indiscernible-extraction axiom. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*}

private theorem finite_homogeneous_bank [Infinite β] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n)) (m : ℕ) :
    ∃N, ∀v : Fin N → β, ∃r : Fin m ↪o Fin N, OrbitIndiscernibleOn H (v ∘ r) Set.univ ∅ := by
  classical
  let O (n : ℕ) := Quotient (actionTupleSetoid H (Fin n))
  let : ∀n, Fintype (O n) := fun n => by
    let : Finite (O n) := finite_assignment_orbits H (Fin n) (by simpa using oligo n)
    exact Fintype.ofFinite _
  let code (n : ℕ) (u : Fin n → β) := ((Fintype.equivFin (O n)) (Quotient.mk _ u)).val
  let cap := (range (m+1)).sup (fun n => Fintype.card (O n))
  obtain ⟨N,hn⟩ := KiwiLean.R052.uniform_ramsey ℕ cap m m
  refine ⟨N,fun v => ?_⟩
  let readAt (i : ℕ) : β := if hi : i<N then v ⟨i,hi⟩ else Classical.arbitrary β
  let col (n : ℕ) (s : Finset ℕ) : ℕ := if h : s.card=n then code n (readAt ∘ s.orderEmbOfFin h) else 0
  let color (s : Finset ℕ) := col s.card s
  obtain ⟨U,hu,hcard,mono⟩ := hn (range N) (by simp) color (by
    intro s _ small
    dsimp only [color,col]; rw [dite_eq_left rfl]
    exact (Fin.isLt _).le.trans (Finset.le_sup (f:=fun n => Fintype.card (O n)) (mem_range.mpr (by omega))))
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hcard
  let e := W.orderEmbOfFin hw
  have en (j) : e j<N := mem_range.mp (hu (hW (W.orderEmbOfFin_mem hw j)))
  let r : Fin m ↪o Fin N := .ofStrictMono (fun j => ⟨e j,en j⟩) (fun _ _ h => e.strictMono h)
  refine ⟨r,?_⟩
  intro n p q _ _
  have sub (f : Fin n ↪o Fin m) : indexBlock (f.trans e) ⊆ U :=
    (indexBlock_subset (fun j => W.orderEmbOfFin_mem hw (f j))).trans hW
  have cn (f : Fin n ↪o Fin m) : color (indexBlock (f.trans e))=code n ((v ∘ r) ∘ f) := by
    change col (indexBlock (f.trans e)).card (indexBlock (f.trans e))=_
    rw [indexBlock_card]
    dsimp only [col]
    rw [dite_eq_left (indexBlock_card _)]
    rw [←orderEmbOfFin_unique' (indexBlock_card (f.trans e)) (indexBlock_mem (f.trans e))]
    apply congrArg (code n)
    funext j
    exact dite_eq_left (en (f j))
  have small : n≤m := by
    have hh := Finset.card_le_card (show indexBlock p ⊆ (Finset.univ : Finset (Fin m)) from subset_univ _)
    simpa only [indexBlock_card,card_univ,Fintype.card_fin] using hh
  have h := mono _ (sub p) _ (sub q) (by simp) (by simpa using small)
  rw [cn,cn] at h
  exact Quotient.exact ((Fintype.equivFin (O n)).injective (Fin.ext h))

private theorem number_slots {τ : Type*} [Fintype τ] (f : τ → ℕ) :
    ∃ (n : ℕ) (r : τ→Fin n), ∀j,(r j).val=f j := by
  classical
  exact ⟨univ.sup f+1,fun j => ⟨f j,Nat.lt_succ_of_le (le_sup (mem_univ j))⟩,fun _ => rfl⟩

private theorem hereditary_point_em [Infinite β] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n))
    (P : (n : ℕ) → (Fin n → β) → Prop)
    (inv : ∀n v w, MatchOrbit H ∅ v w → (P n v ↔ P n w))
    (pull : ∀n m (v : Fin n → β) (e : Fin m ↪o Fin n), P n v → P m (v ∘ e))
    (possible : ∀n, ∃v, P n v) :
    ∃J : ℤ → β, OrbitIndiscernibleOn H J Set.univ ∅ ∧ ∀n (e : Fin n ↪o ℤ), P n (J ∘ e) := by
  classical
  let enum := (nonempty_equiv_of_countable.some : ℕ ≃ ℤ)
  let Stage (n : ℕ) (v : Fin n → β) :=
    (∀k (p : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) → P k (v∘p)) ∧
    ∀k (p q : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) → StrictMono (fun j=>enum (q j).val) → MatchOrbit H ∅ (v∘p) (v∘q)
  let b : Empty → β := Empty.elim
  have empty : parameterEntries b=∅ := by classical simp [parameterEntries]
  have pre {n k : ℕ} {x y : Fin n→β} (h : MatchOrbit H ∅ x y) (p : Fin k→Fin n) :
      MatchOrbit H ∅ (x∘p) (y∘p) := by obtain ⟨g,hg,hf,hm⟩ := h; exact ⟨g,hg,hf,fun j => hm (p j)⟩
  have one (n) (v w : Fin n→β) (h : MatchOrbit H ∅ v w) (ok : Stage n v) : Stage n w :=
    ⟨fun k p hp => (inv _ _ _ (pre h p)).mp (ok.1 k p hp),
      fun k p q hp hq => (pre h p).symm.trans ((ok.2 k p q hp hq).trans (pre h q))⟩
  have equiv (n) (v w : Fin n→β) (h : MatchOrbit H (parameterEntries b) v w) : Stage n v ↔ Stage n w := by
    rw [empty] at h; exact ⟨one n v w h,one n w v h.symm⟩
  have sustains (i j) (h : i≤j) (v : Fin j→β) (ok : Stage j v) : Stage i (takePrefix h v) :=
    ⟨fun k p hp => ok.1 k (fun a => (p a).castLE h) hp,
      fun k p q hp hq => ok.2 k (fun a => (p a).castLE h) (fun a => (q a).castLE h) hp hq⟩
  have ex (n) : ∃v, Stage n v := by
    obtain ⟨N,hn⟩ := finite_homogeneous_bank H oligo n
    obtain ⟨x,hx⟩ := possible N
    obtain ⟨r,hr⟩ := hn x
    let emb : Fin n ↪ ℤ := ⟨fun i => enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map emb
    have hS : S.card=n := by simp [S]
    let s (i : Fin n) : S := ⟨enum i.val,mem_map_of_mem emb (mem_univ i)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin hS).symm (s i)
    have order (i j : Fin n) : rank i<rank j ↔ enum i.val<enum j.val := (S.orderIsoOfFin hS).symm.lt_iff_lt
    let lift {k : ℕ} (p : Fin k → Fin n) (inc : StrictMono (fun j=>enum (p j).val)) : Fin k ↪o Fin n :=
      .ofStrictMono (rank ∘ p) (fun i j h => (order _ _).mpr (inc h))
    refine ⟨(x ∘ r) ∘ rank,?_,?_⟩
    · intro k p inc; exact pull N k x ((lift p inc).trans r) hx
    · intro k p q hp hq; exact hr k (lift p hp) (lift q hq) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness H b oligo Stage equiv sustains ex
  let J := f ∘ enum.symm
  refine ⟨J,?_,?_⟩
  · intro k p q _ _
    obtain ⟨n,r,hr⟩ := number_slots (Sum.elim (enum.symm ∘ p) (enum.symm ∘ q) : Fin k ⊕ Fin k→ℕ)
    let rp (j : Fin k) := r (Sum.inl j)
    let rq (j : Fin k) := r (Sum.inr j)
    have ep (i : Fin k) : enum (rp i).val=p i := by rw [show (rp i).val=enum.symm (p i) from hr (Sum.inl i),enum.apply_symm_apply]
    have eq (i : Fin k) : enum (rq i).val=q i := by rw [show (rq i).val=enum.symm (q i) from hr (Sum.inr i),enum.apply_symm_apply]
    have hp : StrictMono (fun j => enum (rp j).val) := by simpa only [ep] using p.strictMono
    have hq : StrictMono (fun j => enum (rq j).val) := by simpa only [eq] using q.strictMono
    obtain ⟨g,hg,hf,mv⟩ := (ok n).2 k rp rq hp hq
    refine ⟨g,hg,hf,?_⟩; intro i
    change g (f (enum.symm (p i)))=f (enum.symm (q i))
    rw [←show (rp i).val=enum.symm (p i) from hr (Sum.inl i),←show (rq i).val=enum.symm (q i) from hr (Sum.inr i)]
    exact mv i
  · intro k p
    obtain ⟨n,r,hr⟩ := number_slots (enum.symm ∘ p)
    have ep (i : Fin k) : enum (r i).val=p i := by rw [show (r i).val=enum.symm (p i) from hr i,enum.apply_symm_apply]
    have inc : StrictMono (fun j => enum (r j).val) := by simpa only [ep] using p.strictMono
    have eq : (f ∘ Fin.val) ∘ r=J ∘ p := funext (fun i => congrArg f (hr i))
    exact eq ▸ (ok n).1 k r inc

/-- Finite hereditary EM on actual real tuples and finite named parameters;
all finite observations can be retained simultaneously in one real row. -/
theorem hereditary_tuple_row_em [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n, Finite (TupleOrbits G α n)) (D : Finset α) (w : ℕ)
    (P : (n : ℕ) → (Fin n → Fin w → α) → Prop)
    (inv : ∀n v v' (g : G), (∀x∈D,g.val x=x) → (∀i j,g.val (v i j)=v' i j) → (P n v ↔ P n v'))
    (pull : ∀n m (v : Fin n → Fin w → α) (e : Fin m ↪o Fin n), P n v → P m (v ∘ e))
    (possible : ∀n, ∃v, P n v) :
    ∃J : ℤ → Fin w → α, TupleRowIndiscernible G D J ∧ ∀n (e : Fin n ↪o ℤ), P n (J ∘ e) := by
  classical
  let H := pointTupleAction G D w
  let Q (n : ℕ) (x : Fin n→PointTupleSort α w) := ∃v, (∀i,x i=Sum.inr (v i)) ∧ P n v
  have forward (n) (x x' : Fin n→PointTupleSort α w) (h : MatchOrbit H ∅ x x') (hx : Q n x) : Q n x' := by
    obtain ⟨v,hv,ok⟩ := hx
    obtain ⟨f,hf,_,move⟩ := h
    obtain ⟨g,hg,eq⟩ := hf
    let v' (i : Fin n) := g ∘ v i
    refine ⟨v',?_,(inv n v v' ⟨g,hg.1⟩ hg.2 (fun _ _ => rfl)).mp ok⟩
    intro i
    rw [←move i,hv i,←eq]
    rfl
  have hq (n) (x x') (h : MatchOrbit H ∅ x x') := Iff.intro (forward n x x' h) (forward n x' x h.symm)
  obtain ⟨J,ji,ok⟩ := hereditary_point_em H (tuple_sort_oligomorphic G oligo D w) Q hq
    (by rintro n m x e ⟨v,hv,yes⟩; exact ⟨v ∘ e,fun i => hv (e i),pull n m v e yes⟩)
    (by intro n; obtain ⟨v,hv⟩ := possible n; exact ⟨fun i => .inr (v i),v,fun _ => rfl,hv⟩)
  have each (z : ℤ) : ∃t, J z=Sum.inr t := by
    let e : Fin 1 ↪o ℤ := .ofStrictMono (fun _ => z) (fun _ _ h => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim)
    obtain ⟨v,hv,_⟩ := ok 1 e
    exact ⟨v 0,hv 0⟩
  choose v hv using each
  refine ⟨v,?_,?_⟩
  · intro n p q
    obtain ⟨f,hf,_,move⟩ := ji n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    obtain ⟨g,hg,eq⟩ := hf
    refine ⟨⟨g,hg.1⟩,hg.2,?_⟩
    intro i j
    have H : f (J (p i))=J (q i) := move i
    rw [hv,hv,←eq] at H
    exact congrFun (Sum.inr_injective H) j
  · intro n e
    obtain ⟨u,hu,hp⟩ := ok n e
    have eq : u=v ∘ e := by
      funext i; exact Sum.inr_injective ((hu i).symm.trans (hv (e i)))
    exact eq ▸ hp

#print axioms hereditary_tuple_row_em
end KiwiLean.R418
