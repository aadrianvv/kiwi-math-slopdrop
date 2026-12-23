import KiwiLean.S0012.SpineActualAvoidance
import KiwiLean.S0012.SpineLocalAffinity
import Mathlib.Algebra.Order.Floor.Ring

/-! Transfer exponential avoidance to genuine Hellinger affinity between
two consistent boundary measures, with explicit fixed exponential rate. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem actual_affinity_at_level (M U : Tree→Measure BoundaryRay)
    [∀ T,IsProbabilityMeasure (M T)] [∀ T,IsProbabilityMeasure (U T)]
    (T : Tree) (i : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1)
    (w : Tree→ℝ) (m : ℝ) (hm : 0<m)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hMC : ∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B))
    (hUC : ∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      U T (B∩addressCone v)=U T (addressCone v)*U (below T v) (prependRay v ⁻¹' B))
    (hUniform : ∀ n (v : LevelVertex T n),levelMass (U T) T n v=w (below T v.val)/(m^n*w T))
    (N k : ℕ) (e : ℝ) (he : 0≤e)
    (hBad : defectAvoidMass w m (localDefectEvent M U i δ) N k T≤ENNReal.ofReal e) :
    levelAffinity (M T) (U T) T N≤(1-δ^2/8)^k+Real.sqrt e := by
  let p:=actualSplit M T
  let q:=actualSplit U T
  let A:=localDefectEvent M U i δ
  let ρ:=1-δ^2/8
  have hp (v : Address) (j : ℕ) : 0≤p v j := measureReal_nonneg
  have hq (v : Address) (j : ℕ) : 0≤q v j := measureReal_nonneg
  have hρ : 0≤ρ := by dsimp [ρ]; nlinarith
  have hρ' : ρ≤1 := by dsimp [ρ]; linarith [sq_nonneg δ]
  have hD (v : Address) (hv : below T v∈A) : localAffinity T p q v≤ρ := by
    have H : i<T v ∧ δ≤|p v i-q v i| := by
      simpa [A,localDefectEvent,localChildDefect,p,q,actualSplit,below] using hv
    exact single_defect_affinity _ _ _ (fun j _=>hp v j) (fun j _=>hq v j)
      (actual_split_sum_le_one M T v) (actual_split_sum_le_one U T v) i (Finset.mem_range.mpr H.1) δ hδ.le H.2
  have H := path_affinity_defect_bound T p q hp hq (actual_split_sum_le_one M T) (actual_split_sum_le_one U T)
    (fun v=>below T v∈A) ρ hρ hρ' hD N k
  have eL : levelAffinity (M T) (U T) T N=hellinger (level T N) (pathMass p) (pathMass q) := by
    unfold levelAffinity levelMass hellinger
    rw [Finset.univ_eq_attach,Finset.sum_attach (level T N) (fun v : Address=>Real.sqrt ((M T).real (addressCone v)*(U T).real (addressCone v)))]
    apply Finset.sum_congr rfl
    intro v hv
    have hl := (mem_level T N v).mp hv
    rw [actual_split_pathMass M T hMC v hl.2,actual_split_pathMass U T hUC v hl.2]
  let I:=(level T N).filter (fun v=>defectCount (fun u=>below T u∈A) v<k)
  have eB : ENNReal.ofReal (∑ v∈I,pathMass q v)=defectAvoidMass w m A N k T := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _=>pathMass_nonneg q hq v)]
    unfold defectAvoidMass
    apply Finset.sum_congr rfl
    intro v hv
    have hl := (mem_level T N v).mp (Finset.mem_filter.mp hv).1
    rw [spine_path_mass_telescopes w m hm T hP v hl.2,hl.1,actual_split_pathMass U T hUC v hl.2]
    exact congrArg ENNReal.ofReal (hUniform N ⟨v,(Finset.mem_filter.mp hv).1⟩)
  have hB : ∑ v∈I,pathMass q v≤e := by
    rw [←eB] at hBad
    exact (ENNReal.ofReal_le_ofReal_iff he).mp hBad
  rw [eL]
  exact H.trans (add_le_add_right (Real.sqrt_le_sqrt hB) _)

#print axioms actual_affinity_at_level
end
end KiwiLean.S0012
