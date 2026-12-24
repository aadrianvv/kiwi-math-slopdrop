import KiwiLean.P25a.BadPalette

/-! R407, PATCHES §5. Alignment of a finite retained list is enough for
the column comparison. Two retained middle tuples still distinguished
by the exterior would now have equal type over it. This proves uniform
finiteness on the patch side of every carrier. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {w k : ℕ}

theorem no_bad_limit (laws : TupleLaws G) {V : ℚ → Fin (w+1) → α} (ind : TI G V ∅)
    (tag : Tagged G V k) (bad : ∀ n (e : Fin n ↪o ℚ), BadList G k (V ∘ e)) : False := by
  classical
  let n := k+k+4
  let t := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℚ).some
  obtain ⟨_,I,e,D,E,seq,good,hit,sep⟩ := bad n t
  obtain ⟨g,_,move⟩ := ind n e t
  let W (a : ℚ) (j : Fin (w+1)) := g.val (V a j)
  have wtag : Tagged G W k := tag.move (OrderEmbedding.ofStrictMono id strictMono_id)
    g (fun _ _ => rfl)
  have wind : TI G W ∅ := tuple_shift ind g
  have we (i) : e i ∉ E ∧ marker W (e i) = I (e i) :=
    ⟨(hit i).1,(move i 0).trans (hit i).2⟩
  let P : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val+1,by unfold n; omega⟩) (by intro i j ij; simp only [Fin.mk_lt_mk]; omega)
  let Q : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i => ⟨k+3+i.val,by unfold n; omega⟩) (by intro i j ij; simp only [Fin.mk_lt_mk]; omega)
  let a : Fin n := ⟨0,by unfold n; omega⟩
  let b : Fin n := ⟨k+k+3,by unfold n; omega⟩
  let x : Fin n := ⟨k+1,by unfold n; omega⟩
  let y : Fin n := ⟨k+2,by unfold n; omega⟩
  let l : Fin n := ⟨k,by unfold n; omega⟩
  let u : Fin n := ⟨k+3,by unfold n; omega⟩
  have lx : l < x := by change k < k+1; omega
  have xy : x < y := by change k+1 < k+2; omega
  have yu : y < u := by change k+2 < k+3; omega
  obtain ⟨c,lc,cx⟩ := exists_between (e.strictMono lx)
  obtain ⟨f,yf,fu⟩ := exists_between (e.strictMono yu)
  have insideX : e x ∈ Set.Ioo c f := ⟨cx,(e.strictMono xy).trans yf⟩
  have insideY : e y ∈ Set.Ioo c f := ⟨cx.trans (e.strictMono xy),yf⟩
  let : Nonempty (Set.Ioo c f) := ⟨⟨e x,insideX⟩⟩
  let iso := (Order.iso_of_countable_dense ℚ (Set.Ioo c f)).some
  let d : ℚ ↪o ℚ := iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have lp (i : Fin k) : P i ≤ l := by change i.val+1 ≤ k; omega
  have uq (i : Fin k) : u ≤ Q i := by change k+3 ≤ k+3+i.val; omega
  have ap (i : Fin k) : a < P i := by change 0 < i.val+1; omega
  have qb (i : Fin k) : Q i < b := by change k+3+i.val < k+k+3; omega
  have al : a ≤ l := Nat.zero_le k
  have ub : u ≤ b := by change k+3 ≤ k+k+3; omega
  have lo (z : ℚ) : e l < d z := lc.trans (iso z).property.1
  have hi (z : ℚ) : d z < e u := (iso z).property.2.trans fu
  have compare := wtag.column wind seq laws good d (P.trans e) (Q.trans e) (e a) (e b)
    (fun i z => lt_of_le_of_lt (e.monotone (lp i)) (lo z))
    (fun i z => lt_of_lt_of_le (hi z) (e.monotone (uq i)))
    (fun i => e.strictMono (ap i)) (fun i => e.strictMono (qb i))
    (fun z => lt_of_le_of_lt (e.monotone al) (lo z))
    (fun z => lt_of_lt_of_le (hi z) (e.monotone ub))
    (fun i => we (P i)) (fun i => we (Q i)) (we a) (we b)
  let pt (z : Set.Ioo c f) : Fin 1 ↪o ℚ := OrderEmbedding.ofStrictMono (fun _ => iso.symm z)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨r,fr,mv⟩ := compare 1 (pt ⟨e x,insideX⟩) (pt ⟨e y,insideY⟩)
  have pos (i : Fin n) (h : e i ∈ Set.Ioo c f) (j : Fin w) :
      data W (d (pt ⟨e i,h⟩ 0)) j = data (V ∘ t) i j := by
    have eq : d (pt ⟨e i,h⟩ 0) = e i := congrArg Subtype.val (iso.apply_symm_apply _)
    rw [eq]
    exact move i j.succ
  exact sep x y xy.ne ⟨r,r.property,fr,fun j =>
    (congrArg r.val (pos x insideX j).symm).trans ((mv 0 j).trans (pos y insideY j))⟩

theorem uniform_palette [Infinite α] (rows : RowLaws G) (seq : SequenceLaws G)
    (laws : TupleLaws G) (o : ∀ n, Finite (TupleOrbits G α n)) : UniformPatches G := by
  obtain ⟨k,cuts⟩ := uniform_cuts rows seq o
  by_contra no
  obtain ⟨w,V,ind,tag,bad⟩ := bad_limit seq cuts o no
  exact no_bad_limit laws ind tag bad

theorem growth_of_sequence_laws [Infinite α] [Countable α] [DecidableEq α]
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (rows : RowLaws G) (seq : SequenceLaws G) (laws : TupleLaws G) : AtMostExponential G :=
  growth_of_uniform_patches cl o rows laws.tail seq (uniform_palette rows seq laws o)

#print axioms uniform_palette
#print axioms growth_of_sequence_laws
end KiwiLean.P25a
