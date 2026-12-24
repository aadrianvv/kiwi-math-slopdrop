import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval

/-!
# R400: finite based stitching under an open cover

Every small subinterval of the loop lies in one patch. Join every
subdivision vertex to the common basepoint in all patches that
contain that vertex. The resulting small based loops can be multiplied:
in the path-homotopy quotient, every interior connector cancels.
This is the surjectivity part needed here, not a general identification
of the fundamental group's relations.
-/

namespace KiwiLean.R400.TwoOpenCoverLoops

open Set unitInterval
open scoped Topology
open Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The true based class used by the lifting criterion. In Mathlib,
the class of traversal p then q is the product of the class of q then p. -/
def loopClass {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (.mk p)

theorem loopClass_trans {x : X} (p q : Path x x) :
    loopClass (p.trans q) = loopClass q * loopClass p := rfl

theorem loopClass_homotopic {x : X} {p q : Path x x} (same : p.Homotopic q) :
    loopClass p = loopClass q := congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr same)

private def intervalLine (s t : I) : Path s t where
  toFun := Set.Icc.convexComb s t
  continuous_toFun := Set.Icc.continuous_convexComb s t
  source' := Set.Icc.convexComb_zero s t
  target' := Set.Icc.convexComb_one s t

private def subarc {x y : X} (p : Path x y) (s t : I) : Path (p s) (p t) :=
  (intervalLine s t).map p.continuous

private theorem subarc_comp {x y : X} (p : Path x y) (s t u : I) :
    ((subarc p s t).trans (subarc p t u)).Homotopic (subarc p s u) := by
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have related : ((intervalLine s t).trans (intervalLine t u)).Homotopic (intervalLine s u) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have mapped := related.map p.toContinuousMap
  rwa [Path.map_trans] at mapped

private theorem subarc_self {x y : X} (p : Path x y) (s : I) :
    subarc p s s = Path.refl (p s) := by
  ext t
  change p (Set.Icc.convexComb s s t) = p s
  rw [Set.Icc.convexComb_eq]

private def basedCut {x : X} (p : Path x x) (β : ∀ z, Path x z) (s t : I) : Path x x :=
  ((β (p s)).trans (subarc p s t)).trans (β (p t)).symm

private theorem basedCut_comp {x : X} (p : Path x x) (β : ∀ z, Path x z) (s t u : I) :
    ((basedCut p β s t).trans (basedCut p β t u)).Homotopic (basedCut p β s u) := by
  apply Path.Homotopic.Quotient.exact
  have arcs := Path.Homotopic.Quotient.eq.mpr (subarc_comp p s t u)
  simp only [basedCut, mk_trans, mk_symm, trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk (β (p t))).symm
    (Path.Homotopic.Quotient.mk (β (p t))), symm_trans, refl_trans]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk (subarc p s t))
    (Path.Homotopic.Quotient.mk (subarc p t u)), ← mk_trans, arcs]

private theorem basedCut_self {x : X} (p : Path x x) (β : ∀ z, Path x z) (s : I) :
    loopClass (basedCut p β s s) = 1 := by
  unfold loopClass
  rw [FundamentalGroup.one_def]
  congr 1
  simp [basedCut, subarc_self]

private theorem basedCut_whole {x : X} (p : Path x x) (β : ∀ z, Path x z) (atBase : β x = Path.refl x) :
    (basedCut p β 0 1).Homotopic p := by
  have atEnds (z : X) (equal : x = z) : (β z).cast rfl equal = Path.refl x := by
    subst z
    simpa only [Path.cast_rfl_rfl] using atBase
  have whole : (subarc p 0 1).cast p.source.symm p.target.symm = p := by
    ext t
    change p (Set.Icc.convexComb 0 1 t) = p t
    rw [Set.Icc.convexComb_zero_one]
  have cut :
      basedCut p β 0 1 = (((β (p 0)).cast rfl p.source.symm).trans
        ((subarc p 0 1).cast p.source.symm p.target.symm)).trans
          (((β (p 1)).cast rfl p.target.symm).symm) := by
    ext t
    simp only [basedCut, Path.trans_apply, Path.cast_coe, Path.symm_apply]
  rw [cut, atEnds _ p.source.symm, atEnds _ p.target.symm, whole]
  apply Path.Homotopic.Quotient.exact
  simp

private theorem trans_stays {x y z : X} (p : Path x y) (q : Path y z) (s : Set X)
    (hp : ∀ u, p u ∈ s) (hq : ∀ u, q u ∈ s) (u : I) : (p.trans q) u ∈ s := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The subgroup containing all the loops based in a single patch
contains every actual based loop, provided connectors can be chosen
in every patch containing their endpoint. -/
theorem all_loops_mem_of_open_cover {ι : Type*} {x : X}
    (U : ι → Set X) (isOpenPatch : ∀ i, IsOpen (U i)) (covers : ∀ z : X, ∃ i, z ∈ U i)
    (connector : ∀ z : X, ∃ β : Path x z, ∀ i, z ∈ U i → ∀ u, β u ∈ U i)
    (G : Subgroup (FundamentalGroup X x))
    (localLoops : ∀ (i : ι) (p : Path x x), (∀ u, p u ∈ U i) → loopClass p ∈ G)
    (p : Path x x) : loopClass p ∈ G := by
  classical
  let β : ∀ z : X, Path x z := fun z =>
    if eq : x = z then (Path.refl x).cast rfl eq.symm else (connector z).choose
  have root : β x = Path.refl x := by simp [β]
  have chosen (z : X) (i : ι) (s : z ∈ U i) (u : I) : β z u ∈ U i := by
    by_cases eq : x = z
    · subst z
      simpa only [root, Path.refl_apply] using s
    · simpa only [β, dite_eq_right eq] using (connector z).choose_spec i s u
  let C := fun i => p ⁻¹' U i
  have opens : ∀ i, IsOpen (C i) := fun i => (isOpenPatch i).preimage p.continuous
  have cover : (univ : Set I) ⊆ ⋃ i, C i := by
    intro u _
    obtain ⟨i, h⟩ := covers (p u)
    exact mem_iUnion.mpr ⟨i, h⟩
  obtain ⟨t, start, mono, ⟨N, finish⟩, fine⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval opens cover
  have small (j : ℕ) : loopClass (basedCut p β (t j) (t (j + 1))) ∈ G := by
    obtain ⟨i, inside⟩ := fine j
    have ordered : t j ≤ t (j+1) := mono (Nat.le_succ j)
    have vertexL : p (t j) ∈ U i := inside ⟨le_rfl, ordered⟩
    have vertexR : p (t (j+1)) ∈ U i := inside ⟨ordered, le_rfl⟩
    have arc (u : I) : subarc p (t j) (t (j+1)) u ∈ U i :=
      inside ⟨Set.Icc.le_convexComb ordered u, Set.Icc.convexComb_le ordered u⟩
    have back (u : I) : (β (p (t (j+1)))).symm u ∈ U i := chosen _ i vertexR _
    exact localLoops i _ (trans_stays _ _ _
      (trans_stays _ _ _ (chosen _ i vertexL) arc) back)
  have partialClass (j : ℕ) : loopClass (basedCut p β (t 0) (t j)) ∈ G := by
    induction j with
    | zero => rw [basedCut_self]; exact G.one_mem
    | succ j ih =>
      have chain := loopClass_homotopic (basedCut_comp p β (t 0) (t j) (t (j+1)))
      rw [← chain, loopClass_trans]
      exact G.mul_mem (small j) ih
  have finalCut := partialClass N
  rw [start, finish N le_rfl] at finalCut
  rwa [loopClass_homotopic (basedCut_whole p β root)] at finalCut

end
end KiwiLean.R400.TwoOpenCoverLoops
