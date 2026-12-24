import KiwiLean.R513.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace KiwiLean.R513

def realDegreeSeq (H : Finset Edge) : Fin 10 → ℝ :=
  fun i => (degreeSeq H i : ℝ)

def degreeSequences : Set (Fin 10 → ℝ) :=
  {x | ∃ H : Finset Edge, H ⊆ edges ∧ x = realDegreeSeq H}

def degreeSequencePolytope : Set (Fin 10 → ℝ) :=
  convexHull ℝ degreeSequences

def coeffVertices : Set (Edge → ℝ) :=
  (edges : Set Edge).pi (fun _ => ({0, 1} : Set ℝ))

def edgeLinearMap : (Edge → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun c := fun i => ∑ e ∈ edges, c e * if i ∈ e then 1 else 0
  map_add' c d := by
    funext i
    change (∑ e ∈ edges, (c e + d e) * if i ∈ e then 1 else 0) =
      (∑ e ∈ edges, c e * if i ∈ e then 1 else 0) +
        ∑ e ∈ edges, d e * if i ∈ e then 1 else 0
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
  map_smul' r c := by
    funext i
    simp [Finset.mul_sum]

theorem realDegreeSeq_eq_sum (H : Finset Edge) (i : Fin 10) :
    realDegreeSeq H i = ∑ e ∈ H, if i ∈ e then (1 : ℝ) else 0 := by
  simp [realDegreeSeq, degreeSeq]

theorem edgeLinearMap_boolean (H : Finset Edge) (hH : H ⊆ edges) :
    edgeLinearMap (fun e => if e ∈ H then (1 : ℝ) else 0) = realDegreeSeq H := by
  funext i
  change (∑ e ∈ edges, (if e ∈ H then (1 : ℝ) else 0) * if i ∈ e then 1 else 0) =
    realDegreeSeq H i
  rw [realDegreeSeq_eq_sum]
  calc
    (∑ e ∈ edges, (if e ∈ H then (1 : ℝ) else 0) * if i ∈ e then 1 else 0) =
        ∑ e ∈ H, (if e ∈ H then (1 : ℝ) else 0) * if i ∈ e then 1 else 0 := by
      symm
      apply Finset.sum_subset hH
      intro e _ he
      simp [he]
    _ = ∑ e ∈ H, if i ∈ e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [he]

theorem image_edgeLinearMap_coeffVertices :
    edgeLinearMap '' coeffVertices = degreeSequences := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    let H := edges.filter (fun e => c e = 1)
    have hH : H ⊆ edges := Finset.filter_subset _ _
    refine ⟨H, hH, ?_⟩
    have hc01 (e : Edge) (he : e ∈ edges) : c e = 0 ∨ c e = 1 := by
      have h := hc e he
      simpa [coeffVertices] using h
    calc
      edgeLinearMap c = edgeLinearMap (fun e => if e ∈ H then (1 : ℝ) else 0) := by
        funext i
        change (∑ e ∈ edges, c e * if i ∈ e then 1 else 0) =
          ∑ e ∈ edges, (if e ∈ H then (1 : ℝ) else 0) * if i ∈ e then 1 else 0
        apply Finset.sum_congr rfl
        intro e he
        rcases hc01 e he with hc0 | hc1
        · have heH : e ∉ H := by simp [H, hc0]
          simp [hc0, heH]
        · have heH : e ∈ H := by simp [H, he, hc1]
          simp [hc1, heH]
      _ = realDegreeSeq H := edgeLinearMap_boolean H hH
  · rintro ⟨H, hH, rfl⟩
    let c : Edge → ℝ := fun e => if e ∈ H then 1 else 0
    refine ⟨c, ?_, edgeLinearMap_boolean H hH⟩
    intro e _
    by_cases he : e ∈ H <;> simp [c, he]

theorem polytope_eq_map_hull :
    degreeSequencePolytope = edgeLinearMap '' convexHull ℝ coeffVertices := by
  change convexHull ℝ degreeSequences = _
  rw [LinearMap.image_convexHull, image_edgeLinearMap_coeffVertices]

noncomputable def certCoeff (e : Edge) : ℝ := (coeffNum e : ℝ) / 2

theorem certCoeff_mem (e : Edge) : certCoeff e ∈ Set.Icc 0 1 := by
  unfold certCoeff coeffNum
  split_ifs <;> norm_num

theorem certCoeff_mem_hull : certCoeff ∈ convexHull ℝ coeffVertices := by
  refine mem_convexHull_pi (s := (edges : Set Edge))
    (t := fun _ => ({0, 1} : Set ℝ)) ?_
  intro e _
  rw [convexHull_pair, segment_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num)]
  exact certCoeff_mem e

theorem hole_certificate_real (i : Fin 10) :
    2 * (hole i : ℝ) = ∑ e ∈ edges, (coeffNum e : ℝ) * if i ∈ e then 1 else 0 := by
  exact_mod_cast hole_certificate i

theorem hole_mem_polytope :
    (fun i => (hole i : ℝ)) ∈ degreeSequencePolytope := by
  rw [polytope_eq_map_hull]
  refine ⟨certCoeff, certCoeff_mem_hull, ?_⟩
  funext i
  change (∑ e ∈ edges, ((coeffNum e : ℝ) / 2) * if i ∈ e then (1 : ℝ) else 0) =
    (hole i : ℝ)
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact (hole_certificate_real i).symm

theorem r513_ranked_closure :
    ∃ z : Fin 10 → ℤ,
      (fun i => (z i : ℝ)) ∈ degreeSequencePolytope ∧
      ∀ H : Finset Edge, H ⊆ edges → ¬(∀ i, (degreeSeq H i : ℤ) = z i) := by
  refine ⟨hole, hole_mem_polytope, ?_⟩
  intro H hH hdeg
  exact not_realizable H hH hdeg


#print axioms KiwiLean.R513.zeroEdges_eq
#print axioms KiwiLean.R513.positiveWeight
#print axioms KiwiLean.R513.hole_weight
#print axioms KiwiLean.R513.hole_certificate
#print axioms KiwiLean.R513.even_positiveEdgeParity
#print axioms KiwiLean.R513.even_zeroEdgeParity
#print axioms KiwiLean.R513.not_even_holeParity
#print axioms KiwiLean.R513.not_realizable
#print axioms KiwiLean.R513.image_edgeLinearMap_coeffVertices
#print axioms KiwiLean.R513.certCoeff_mem_hull
#print axioms KiwiLean.R513.hole_mem_polytope
#print axioms KiwiLean.R513.r513_ranked_closure

end KiwiLean.R513
