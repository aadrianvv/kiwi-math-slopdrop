import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.SpectralHint

/-! A single source table may be used for both signs, including the character at
the squared class. The norm and the nonzero entries certify the complete table. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

def cachedPair (n : ℕ) (X : Multiset ℕ → ℤ) (v c : List ℕ) : ℤ × ℤ :=
  let z := rowCutType c
  let x := X z
  let y := X (z.bind (reducedPowerPiece 2))
  let w := (classSize n z : ℤ)
  let t := scanShort v c
  (w * (x^2 + 1*y) * t, w * (x^2 + -1*y) * t)

theorem class_sq {n : ℕ} {u : Multiset ℕ} (h : u ∈ quickClassCatalogue n) :
    u.bind (reducedPowerPiece 2) ∈ quickClassCatalogue n := by
  rw [quickClassCatalogue_eq] at h ⊢
  let g := cycleRep n u
  have he : g.cycleType = u := cycleRep_realizes h
  rw [←he,←reducedCycleType_sq]
  exact cycleType_mem _

def SourceTable (n : ℕ) (u : List ℕ) (X : Multiset ℕ → ℤ) :=
  ∀ c ∈ quickClassCatalogue n, X c = directEndpoint u (quickFullRows n c)

theorem table_of_norm {n : ℕ} {u : List ℕ} (X : Multiset ℕ → ℤ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i) (size : u.sum = n)
    (norm : ((quickPartitionRows n n).map (sourceTerm n X)).sum = (n.factorial:ℤ))
    (ok : (quickPartitionRows n n).all (scanSourceHint X u) = true) :
    SourceTable n u X := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have H := sparse_source (canonicalTableau A C) X norm
  rw [E,←scan_source_eq] at H
  exact H ok

theorem cached_suffices {n : ℕ} {u v : List ℕ} {X : Multiset ℕ → ℤ} {a b : ℤ}
    (valid : SourceTable n u X) (wide : u.length ≤ readRow u 0)
    (terms : ((quickPartitionRows n n).map (cachedPair n X v)).sum = (a,b))
    (p : 0 < a) (q : 0 < b) : ∀ r : Bool, 0 < shortNumerator n u v r := by
  refine pair_suffices ?_ p q
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) terms
  intro c hc
  have mem : rowCutType c ∈ quickClassCatalogue n :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hc,rfl⟩)
  rw [quickPartitionRows_eq] at hc
  have eq := quickFullRows_cut n c ((mem_partitionRows _ _ _).mp hc)
  simp only [twoSigns,cachedPair,scanShort,not_lt.mpr wide,ite_false,scan_endpoint_eq,
    valid _ mem,valid _ (class_sq mem),eq]

#print axioms table_of_norm
#print axioms cached_suffices
end
end KiwiLean.S0047.FiniteCore.Pieces
