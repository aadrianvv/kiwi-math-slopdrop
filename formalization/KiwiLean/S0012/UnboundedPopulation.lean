import KiwiLean.S0012.Branching
import KiwiLean.S0012.ActualOffspringLaw
import KiwiLean.S0012.GeometricSchedule
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The normalized population of the heavy witness has unbounded essential
support: condition on one genuinely large root and on its finitely many
independent children all exceeding one half. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem heavy_has_large_atom (n : ℕ) : ∃ k : ℕ,n≤k ∧ offspring {k} ≠ 0 := by
  obtain ⟨j,hj⟩:= (tendsto_atTop.1 markerDegree_strictMono.tendsto_atTop n).exists
  refine ⟨markerDegree j,hj,?_⟩
  rw [←degree_preserving.map_eq,Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono (show ({j+1}:Set ℕ) ⊆ degree ⁻¹' {markerDegree j} from
    fun x hx => by obtain rfl := Set.mem_singleton_iff.mp hx; rfl))
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.ofReal_pos.mpr (prob_pos (j+1))

theorem population_upper_unbounded (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hun : ∀ n : ℕ, ∃ k : ℕ,n≤k ∧ ν {k}≠0) {W : Tree→ℝ} (hW : Measurable W)
    (hI : Integrable W (gw ν)) (hmean : ∫ T,W T ∂gw ν = 1) {m : ℝ} (hm : 0<m)
    (hsm : ∀ᵐ T ∂gw ν, W T = (∑ i∈Finset.range (T []),W (below T [i]))/m) (t : ℝ) :
    0<gw ν {T | t<W T} := by
  let E := {T : Tree | (1/2:ℝ)<W T}
  have hmE : MeasurableSet E := measurableSet_lt measurable_const hW
  have hp : gw ν E≠0 := by
    intro hz
    have H : ∀ᵐ T ∂gw ν,W T≤1/2 := by simpa only [ae_iff,not_le] using hz
    have hh := integral_mono_ae hI (integrable_const (1/2 : ℝ)) H
    rw [hmean,integral_const,probReal_univ,one_smul] at hh
    norm_num at hh
  obtain ⟨n,hn⟩ := exists_nat_gt (2*m*t)
  obtain ⟨k,hk,hkpos⟩ := hun n
  let G := {T : Tree | T []=k}
  let H := Set.pi (Finset.range k : Set ℕ) (fun _ => E)
  have hmG : MeasurableSet[coords (strictDesc [])ᶜ] G := root_coord_outside [] (measurableSet_singleton _)
  have hmH : MeasurableSet H := MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => hmE)
  have hP : 0<gw ν (G ∩ forest [] ⁻¹' H) := by
    rw [fresh_forest ν [] hmG hmH,show gw ν G=ν {k} from
      (root_preserving ν).measure_preimage (s:={k}) (measurableSet_singleton _).nullMeasurableSet]
    unfold H; rw [Measure.infinitePi_pi _ (fun _ _ => hmE)]
    simp only [Finset.prod_const, Finset.card_range]
    exact mul_pos (pos_iff_ne_zero.mpr hkpos) (pow_pos (pos_iff_ne_zero.mpr hp) _)
  apply hP.trans_le (measure_mono_ae ?_)
  filter_upwards [hsm] with T ht h
  have hroot : T []=k := h.1
  have hh (i : ℕ) (hi : i∈Finset.range k) : 1/2≤W (below T [i]) := by
    exact (show (1/2:ℝ)<W (below T [i]) from h.2 i hi).le
  have he := Finset.sum_le_sum hh
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  change t<W T; rw [ht,hroot,lt_div_iff₀ hm]
  have hk' : (n:ℝ)≤k := by exact_mod_cast hk
  nlinarith

#print axioms population_upper_unbounded
end
end KiwiLean.S0012
