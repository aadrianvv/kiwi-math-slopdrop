import KiwiLean.Wave5_7

namespace KiwiLean.Wave5_7

open Relation Finset SimpleGraph
open scoped Classical

theorem wave5_7_ranked_closure :
    (∀ {T V E : Type*} [Fintype T] [Fintype V] (ends : E → V × V) (S : Finset E)
      (X : Finset V) (w L : ℕ) (_D : TreeBags (T:=T) ends S w)
      (_hX : X.Nonempty) (_hloop : ∀ e ∈ S, (ends e).1 ≠ (ends e).2)
      (_hsimple : Set.InjOn (fun e => ({(ends e).1,(ends e).2} : Finset V)) ↑S)
      {F : Finset E} (_hF : F ⊆ S) (_hL : F.card ≤ L) (_hConn : connects ends F X),
      ∃ K : Finset E, Preserves ends S K X ∧
        K.card ≤ 2*X.card*((w+1).choose 2) + 4*X.card*(2^(2*w+2)*L)) ∧
    (∀ {V : Type*} [Fintype V] {T : Type*} [Fintype T]
      (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ} (_hk : 0 < k)
      (v : Fin k ↪ V)
      (_hstep : ∀ i j : Fin k, i.val+1 = j.val → G.Adj (v i) (v j))
      (w : ℕ) (_D : TreeBags (T:=T) symEnds G.edgeFinset w),
      ∃ K : Finset (Sym2 V), Preserves symEnds G.edgeFinset K (univ.image v) ∧
        K.card ≤ 2*k*((w+1).choose 2) + 4*k*(2^(2*w+2)*(k-1))) ∧
    (∀ d : ℕ, 0 < d → Nonempty (TreeBags (T:=WheelBagIndex d) symEnds (wheelEdges d) 3)) ∧
    (∀ (d : ℕ) (hd : 0 < d) (H : Finset (Sym2 (WheelV d))),
      Preserves symEnds (wheelEdges d) H (wheelRim hd) →
      (wheelRim hd).card ^ 2 / 8 ≤ H.card) ∧
    (∀ (d : ℕ) (_hd : 0 < d),
      Function.Injective (wheelPoint (d:=d)) ∧
      (∀ a b v : WheelV d, (wheel d).Adj a b →
        ¬ OpenSegment (wheelPoint a) (wheelPoint b) (wheelPoint v)) ∧
      ∀ (a b c e : WheelV d) (P : Plane), (wheel d).Adj a b → (wheel d).Adj c e →
        OpenSegment (wheelPoint a) (wheelPoint b) P →
        OpenSegment (wheelPoint c) (wheelPoint e) P → s(a,b) = s(c,e)) ∧
    (∀ (d : ℕ) (hd : 0 < d),
      (∀ v : WheelV d, triangleClosed (wheelSpan d) (wheelPoint v)) ∧
      (∀ v : WheelV d, triangleBorder (wheelSpan d) (wheelPoint v) ↔ ∃ i, v = rimVertex hd i) ∧
      ∀ P : Plane, triangleBorder (wheelSpan d) P ↔ rimTrace (d:=d) P) ∧
    (∀ (d : ℕ) (hd : 0 < d) (i j : Fin (8*d)),
      (wheel d).Adj (rimVertex hd i) (rimVertex hd j) ↔
        rimAdj (8*d) i.val j.val) ∧
    (∀ (d : ℕ) (_hd : 0 < d) (a b : WheelV d) (P : Plane),
      ClosedSegment (wheelPoint a) (wheelPoint b) P →
        triangleClosed (wheelSpan d) P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T V E _ _ ends S X w L D hX hloop hsimple F hF hL hConn
    exact exact_sparsifier_bounded_width ends S X w L D hX hloop hsimple hF hL hConn
  · intro V _ T _ G _ k hk v hstep w D
    exact exact_sparsifier_boundary_cycle G hk v hstep w D
  · intro d hd
    exact ⟨wheelBags hd⟩
  · intro d hd H hH
    exact wheel_steiner_lower hd H hH
  · intro d hd
    exact wheel_planar_drawing hd
  · intro d hd
    exact wheel_outer_rim hd
  · intro d hd i j
    exact rim_vertices_adj hd i j
  · intro d hd a b P hP
    exact wheel_drawing_edges_in_triangle hd a b P hP

#print axioms exact_sparsifier_bounded_width
#print axioms exact_sparsifier_boundary_cycle
#print axioms wheelBags
#print axioms wheel_steiner_lower
#print axioms wheel_planar_drawing
#print axioms wheel_outer_rim
#print axioms rim_vertices_adj
#print axioms wheel_drawing_edges_in_triangle
#print axioms wave5_7_ranked_closure

end KiwiLean.Wave5_7
