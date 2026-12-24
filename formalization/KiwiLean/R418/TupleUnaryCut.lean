import KiwiLean.R418.UnaryCutCoordinates
import KiwiLean.R418.UnaryCutBank
import KiwiLean.R418.NamedTupleDenseStretch
import KiwiLean.R418.ComponentHalfGraphs

/-! A direct ordinary-stability argument on actual groups. If an arbitrary finite-width
indiscernible row (over arbitrary finite named parameters) changes type after naming one
real singleton at a persistent cut, that change itself constructs a finite-arity canonical
formula with arbitrarily large singleton-vs-tuple halfgraphs. At finite normalized lower
rate, in their absence each real parameter costs at most one row exception. -/
namespace KiwiLean.R418
open Filter Finset UnaryCutCoordinates UnaryCutBank
variable {α ι : Type*} [LinearOrder ι] [NoMinOrder ι] [NoMaxOrder ι] [Infinite ι]

omit [NoMinOrder ι] [NoMaxOrder ι] [Infinite ι] in
private theorem sides_of_failure {γ : Type*} {H : Subgroup (Equiv.Perm γ)} {J : ι→γ} {v:γ}
    (C : SplitProfile H J v) (bad : ¬OrbitIndiscernibleOn H J (C.L∪C.R) {v}) : C.L.Nonempty ∧ C.R.Nonempty := by
  classical
  constructor
  · by_contra no; apply bad; intro n p q hp hq; apply C.same _ _ _ hp hq
    have E := Set.not_nonempty_iff_eq_empty.mp no; simp [leftCount,E]
  · by_contra no; apply bad; intro n p q hp hq; apply C.same _ _ _ hp hq
    have size (f : Fin n↪oι) (h:∀j,f j∈C.L∪C.R) : leftCount C.L f=n := by
      have sub (x:ι) (hx:x∈indexBlock f) : x∈C.L := by
        obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact (h j).resolve_right (fun hr=>no ⟨_,hr⟩)
      rw [leftCount,filter_true_of_mem sub,indexBlock_card]
    rw [size p hp,size q hq]

/-- The order on the whole tuple row was indiscernible over D, not assumed free.
Fix the left side of the distinguishing adjacent counts for one canonical orbit atom.
A transport of the entire bank changes the named scalar, and preserves the parameters. -/
theorem tuple_cut_yields_singleton_halfgraphs (G : Subgroup (Equiv.Perm α)) (D:Finset α)
    {w:ℕ} (I:ι→Fin w→α) (ind:TupleRowIndiscernible G D I) (y:α)
    (C : SplitProfile (pointTupleAction G D w) (fun j=>Sum.inr (I j)) (Sum.inl y))
    (bad : ¬OrbitIndiscernibleOn (pointTupleAction G D w) (fun j=>Sum.inr (I j)) (C.L ∪ C.R) {Sum.inl y}) :
    ∃ (k : ℕ) (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),SingletonHalfGraphs G ψ := by
  classical
  let H := pointTupleAction G D w
  let K (j:ι) : PointTupleSort α w := Sum.inr (I j)
  let J := C.L ∪ C.R
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := sides_of_failure C bad
  have low : (J∩C.L).Infinite := (Set.Iio_infinite l).mono (fun x hx=>by have h:=C.lower (le_of_lt hx) hl; exact ⟨Or.inl h,h⟩)
  have high : (J\C.L).Infinite := (Set.Ioi_infinite r).mono (fun x hx=>by have h:=C.upper (le_of_lt hx) hr; exact ⟨Or.inr h,fun hh=>Set.disjoint_left.mp C.separated hh h⟩)
  obtain ⟨n,t,test⟩ := adjacent_cut_witness K (.inl y) J C.L low high C.same bad
  obtain ⟨p,hp,pc⟩ := realize_left_count J C.L low high t.isLt.le
  let k := Width D n w
  let ψ := orbitAtom G (word y (mark D I p))
  refine ⟨k,ψ,?_⟩
  intro m
  obtain ⟨a,b,ha,hb,sep⟩ := common_extreme_banks (ι:=ι) (fun _:Unit=>C.L) (fun _:Unit=>C.R)
    (fun _=>C.lower) (fun _=>C.upper) (fun _=>⟨l,hl⟩) (fun _=>⟨r,hr⟩) ∅ (n+m+n)
  let dest := bankList a b sep (n+m)
  let src (i:Fin m) := bankList a b sep (n+i.val+1)
  choose g gd gm using fun i:Fin m=>ind (n+m+n) (src i) dest
  let yd (i:Fin m) := (g i).val y
  let words (j:Fin m) := (window t m j).trans dest
  let original (i j : Fin m) := (window t m j).trans (src i)
  refine ⟨yd,?_⟩
  intro j
  refine ⟨mark D I (words j),?_⟩
  intro i
  have hc := window_counts t i j C.L C.R C.separated a b sep (fun z=>(ha z).2 ()) (fun z=>(hb z).2 ())
  have hsub : ∀u,original i j u∈J := hc.1
  have count : leftCount C.L (original i j)=if j ≤ i then t.val+1 else t.val := hc.2
  have transport : MatchOrbit G ∅ (word y (mark D I (original i j))) (word (yd i) (mark D I (words j))) :=
    (match_word G D I y (yd i) (original i j) (words j)).mpr ⟨g i,rfl,gd i,fun u v=>gm i (window t m j u) v⟩
  change ψ.Realize (word (yd i) (mark D I (words j))) ↔ i < j
  rw [realize_orbitAtom]
  refine ⟨?_,?_⟩
  · intro yes
    by_contra notlt
    have bad' := test p (original i j) hp hsub pc (count.trans (ite_eq_left (le_of_not_gt notlt)))
    exact bad' ((match_named G D I y p (original i j)).mpr (yes.trans transport.symm))
  · intro lt
    have same := C.same n p (original i j) hp hsub (pc.trans (count.trans (ite_eq_right (not_le_of_gt lt))).symm)
    exact ((match_named G D I y p (original i j)).mp same).trans transport

/-- Singleton removal on an arbitrary finite-tuple row and arbitrary named constants.
The width of either the row or the future fixed formula does not enter the bound of one. -/
theorem tuple_row_one_exception_of_no_unary [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    (D:Finset α) {w:ℕ} (I:ι→Fin w→α) (ind:TupleRowIndiscernible G D I) (y:α) :
    ∃e:Option ι,TupleRowIndiscernible G (insert y D) (fun j : {i:ι // some i ≠ e}=>I j.val) := by
  classical
  let H := pointTupleAction G D w
  let K (j:ι) : PointTupleSort α w := Sum.inr (I j)
  obtain ⟨C,e,cover⟩ := one_exception_cut_of_intersecting_intervals (G:=H) K (.inl y)
    (fun _ _ _ _ ha hb=>finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo finite D I ind y ha hb)
  have good : OrbitIndiscernibleOn H K (C.L∪C.R) {Sum.inl y} := by
    by_contra bad
    obtain ⟨k,ψ,order⟩ := tuple_cut_yields_singleton_halfgraphs G D I ind y C bad
    exact noH k ψ order
  refine ⟨e,?_⟩
  intro n p q
  let v := OrderEmbedding.subtype (fun j : ι=>some j ≠ e)
  have h := good n (p.trans v) (q.trans v) (fun j=>cover _ (p j).property) (fun j=>cover _ (q j).property)
  obtain ⟨g,gy,gd,gm⟩ := (match_word G D I y y (p.trans v) (q.trans v)).mp ((match_named G D I y (p.trans v) (q.trans v)).mp h)
  exact ⟨g,fun x hx=>(mem_insert.mp hx).elim (fun eq=>by cases eq; exact gy) (gd x),gm⟩

#print axioms tuple_cut_yields_singleton_halfgraphs
#print axioms tuple_row_one_exception_of_no_unary
end KiwiLean.R418
