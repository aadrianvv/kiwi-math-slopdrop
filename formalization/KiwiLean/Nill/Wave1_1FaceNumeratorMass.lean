import KiwiLean.Nill.Wave1_1NumeratorMass

open Set Filter MeasureTheory Polynomial
open scoped Pointwise Topology Polynomial PowerSeries
namespace KiwiLean.Wave1_1

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

theorem actual_face_ordinary_mass (A : Module.Basis K ℝ E) {S : Set E}
    (hS : S.Finite) (hA : S ⊆ Submodule.span ℤ (range A))
    (F : exposedFaceSet (convexHull ℝ S)) :
    (ordinaryNumerator A F).eval 1 =
      ((exposedFaceRank (F:Set E)-1).factorial:ℝ) * actualFaceVolume A hS hA F := by
  classical
  by_cases hn : (F : Set E).Nonempty
  · let T := Classical.choice (actual_face_standard_chart A hS hA F.property hn)
    let d := exposedFaceRank (F:Set E)-1
    let M := T.model
    let : Nonempty M.vertices := M.nonempty.to_subtype
    let v : M.vertices → Fin d → ℝ := Subtype.val
    have he : range v = M.vertices := Subtype.range_coe
    have H := integerPiCount_tendsto_volume v (fun j => M.integral j.val j.property) (he ▸ M.fullSpan)
    rw [he] at H
    change Tendsto (fun n : ℕ => (integerPiCount d (convexHull ℝ (M.vertices : Set (Fin d → ℝ))) n:ℝ) / (n:ℝ)^d) atTop (𝓝 M.vol) at H
    have Hc : Tendsto (fun n : ℕ => (ambientCount A F n:ℝ) / (n:ℝ)^d) atTop (𝓝 M.vol) :=
      H.congr' (Filter.Eventually.of_forall (fun n => by exact congrArg (fun z : ℕ => (z:ℝ)/(n:ℝ)^d) (M.counts n)))
    have hr : 0 < exposedFaceRank (F:Set E) := by simp [exposedFaceRank,hn]
    have hh := ordinaryNumerator_exact_of_face A hS hA F.property hn
    have he' : exposedFaceRank (F : Set E) = d+1 := by dsimp [d]; omega
    rw [he'] at hh
    exact (numerator_mass_from_count_limit d (fun n => ambientCount A F n) M.vol _
      hh Hc).trans (congrArg (fun v => (d.factorial:ℝ)*v) (actualFaceVolume_eq_of_model A hS hA F hn M).symm)
  · have he : (F:Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [ordinaryNumerator,ite_eq_right hn,eval_one,actualFaceVolume,dite_eq_right hn]
    simp [he,exposedFaceRank]

#print axioms actual_face_ordinary_mass
end KiwiLean.Wave1_1
