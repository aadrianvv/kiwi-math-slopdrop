import KiwiLean.P25a.PairedRows

/-! R407, PATCHES §4. Replace widening by hereditary finite extraction
from shifted copies of a single cut. The arity through which all tests
are quiet is preserved while some longer test is retained at every row. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {n m k r : ℕ}

private def pattern (G : GroupOn α) (k r n : ℕ) (v : Fin n → Fin 2 → α) :=
  (∃ (I : ℚ ↪ α) (e : Fin n ↪o ℚ), Carrier G I ∧ ∀ i, v i 0 = I (e i)) ∧
  ∀ i, Quiet G (fun j => v j 0) (v i 1) {j | j ≠ i} k ∧
    Tracks G (fun j => v j 0) (v i 1) i r

private theorem pattern_move {v : Fin n → Fin 2 → α} {w : Fin m → Fin 2 → α}
    (e : Fin m ↪o Fin n) (g : G) (d : ∀ i j, g.val (v (e i) j) = w i j)
    (h : pattern G k r n v) : pattern G k r m w := by
  obtain ⟨⟨I,p,seq,hit⟩,ok⟩ := h
  refine ⟨⟨_,e.trans p,seq.shift g,fun i => (d i 0).symm.trans (congrArg g.val (hit _))⟩,?_⟩
  intro i
  exact ⟨(ok (e i)).1.transport g (d i 1) e (fun j => d j 0)
    (fun _ ne => e.injective.ne ne),Tracks.transport g (d i 1) e (fun j => d j 0) (ok _).2⟩

private theorem pattern_supply {I : ℚ ↪ α} (seq : Carrier G I) {y : α}
    (hy : y ∈ PersistentPatch G I) (C : SplitProfile G I y)
    (quiet : Quiet G I y (C.L ∪ C.R) k) (bad : ¬Quiet G I y (C.L ∪ C.R) r) (n) :
    ∃ v, pattern G k r n v := by
  let e := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℚ).some
  choose g t _ d sides using fun i : Fin n => shift_data
    (I := I) (D := ∅) (E := ∅) (seq.1.mono (Set.subset_univ _))
    e (by simp) i (fun _ : Unit => y) (fun _ => hy) (fun _ => C)
  let v (i : Fin n) (j : Fin 2) := if j = 0 then I (e i) else (g i).val y
  refine ⟨v,⟨I,e,seq,fun _ => rfl⟩,?_⟩
  intro i
  obtain ⟨l,u⟩ := sides i ()
  have h : (g i).val y = v i 1 := rfl
  have move (j) : (g i).val (I (t i j)) = v j 0 := d i j
  exact ⟨quiet.transport (g i) h (t i) move
    (fun j _ => (le_or_gt j i).elim (fun p => Or.inl (l j p)) (fun p => Or.inr (u j p))),
    track_shift C bad (g i) h (t i) move (fun j p => l j p.le) u⟩

structure PairAt (G : GroupOn α) (k : ℕ) (I Y : ℚ ↪ α) : Prop where
  left : Carrier G I
  right : Carrier G Y
  paired : Paired G I Y
  quiet : ∀ i, Quiet G I (Y i) {j | j ≠ i} k
  test : ∃ r, ∀ i, Tracks G I (Y i) i r

theorem pair_at [Infinite α] (laws : RowLaws G) (o : ∀ n, Finite (TupleOrbits G α n))
    (no : ¬ShortCuts G k) : ∃ I Y, PairAt G k I Y := by
  classical
  unfold ShortCuts at no
  push Not at no
  obtain ⟨I,seq,y,hy,C,quiet⟩ := no
  obtain ⟨r,bad⟩ := finite_witness C hy
  obtain ⟨v,ind,all⟩ := dense_em o 2 (pattern G k r)
    (fun _ _ _ => pattern_move (OrderEmbedding.ofStrictMono id strictMono_id))
    (fun _ _ _ e => pattern_move e (1 : G) (fun _ _ => rfl))
    (pattern_supply seq hy C quiet bad)
  let m (i : ℚ) := v i 0
  let t (i : ℚ) := v i 1
  have p : Paired G m t := by
    intro n e f
    obtain ⟨g,_,d⟩ := ind n e f
    exact ⟨g,fun i => d i 0,fun i => d i 1⟩
  have a : ∀ i, Quiet G m (t i) {j | j ≠ i} k :=
    quiet_all (fun n _ e i => ((all n e).2 i).1)
  have b : ∀ i, Tracks G m (t i) i r :=
    tracks_all (fun n e i => ((all n e).2 i).2)
  obtain ⟨J,ej,cj⟩ := carrier_of_lists laws p.ind (fun n e => (all n e).1)
  obtain ⟨Y,ey,cy⟩ := p.second_carrier laws b
  refine ⟨J,Y,cj,cy,?_,?_,r,?_⟩
  · rwa [ej,ey]
  · rwa [ej,ey]
  · rwa [ej,ey]

#print axioms pair_at
end KiwiLean.P25a
