import KiwiLean.P6a.PolytopeStability
import KiwiLean.P6a.GraphRates
import KiwiLean.P6a.Rates
import KiwiLean.P6a.Universal
import KiwiLean.P6a.Attainment

/-! # Sharp rates for linear extensions at all interior densities

The extrema run over all partial orders on finite types of the prescribed
cardinality. Each comparable unordered pair is counted once. -/
namespace KiwiLean.P6a
open Filter Real Topology

variable {h : ℝ → ℝ} {δ : ℝ}

/-- The maximum count, normalized by the number of unrestricted permutations. -/
theorem upper_rate (H : Scalar.Profile h) (hd : 0 < δ) (hd' : δ < 1) :
    Tendsto (fun n : ℕ => ((fPlus n δ : ℝ) / n.factorial) ^ (1 / (n:ℝ)))
      atTop (𝓝 (exp (-h (1-δ)))) := by
  apply root_limit
  intro ε he
  filter_upwards [attain H hd hd' he,universal H hd hd' he] with n hl hu
  obtain ⟨c,e,hce,hc,hle⟩ := hl.1
  have hb := bounded_extensions n δ
  have hmax : ∃ c, Realizes n c (fPlus n δ) ∧ δ * (n.choose 2 : ℝ) ≤ c :=
    Nat.sSup_mem (s := {e | ∃ c, Realizes n c e ∧ δ * (n.choose 2 : ℝ) ≤ c}) ⟨e,c,hce,hc⟩ hb
  obtain ⟨c',hc',hdens⟩ := hmax
  have hle' : e ≤ fPlus n δ := le_csSup hb ⟨c,hce,hc⟩
  exact ⟨hle.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle') (by positivity)),
    (hu _ _ hc').1 hdens⟩

/-- The minimum count when the density is bounded from above. -/
theorem lower_rate (H : Scalar.Profile h) (hd : 0 < δ) (hd' : δ < 1) :
    Tendsto (fun n : ℕ => (fMinus n δ : ℝ) ^ (1 / (n:ℝ))) atTop (𝓝 (exp (h δ))) := by
  apply root_limit
  intro ε he
  filter_upwards [attain H hd hd' he,universal H hd hd' he] with n hl hu
  obtain ⟨c,e,hce,hc,hle⟩ := hl.2
  let S := {e | ∃ c, Realizes n c e ∧ (c:ℝ) ≤ δ * (n.choose 2 : ℝ)}
  have hm : e ∈ S := ⟨c,hce,hc⟩
  obtain ⟨c',hc',hdens⟩ := Nat.sInf_mem (show S.Nonempty from ⟨e,hm⟩)
  exact ⟨(hu _ _ hc').2 hdens,(Nat.cast_le.mpr (Nat.sInf_le hm)).trans hle⟩

/-- A single entropy profile works simultaneously at all interior densities. -/
theorem extremal_rates :
    ∃ h : ℝ → ℝ, Scalar.Profile h ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      Tendsto (fun n : ℕ => ((fPlus n δ : ℝ) / n.factorial) ^ (1 / (n:ℝ)))
        atTop (𝓝 (exp (-h (1-δ)))) ∧
      Tendsto (fun n : ℕ => (fMinus n δ : ℝ) ^ (1 / (n:ℝ))) atTop (𝓝 (exp (h δ))) := by
  obtain ⟨h,H⟩ := Scalar.exists_profile
  exact ⟨h,H,fun _ hd hd' => ⟨upper_rate H hd hd',lower_rate H hd hd'⟩⟩

#print axioms upper_rate
#print axioms lower_rate
#print axioms extremal_rates
#print axioms Scalar.Profile.entropy
#print axioms Scalar.Profile.attained
#print axioms sum_log_le
#print axioms grid_mahler
#print axioms grid_upper
#print axioms grid_orders
#print axioms orders_limit
#print axioms gridInner_limit
#print axioms volume_extensions
#print axioms volume_product
#print axioms graph_rates
#print axioms Scalar.Profile.positive_masses
#print axioms Scalar.Profile.entropy_unique
#print axioms mem_stablePolytope
#print axioms mem_stablePolytope_compGraph
#print axioms stableInner_limit
#print axioms stable_volume_extensions
#print axioms stable_volume_product
#print axioms stable_graph_rates
#print axioms graph_polytope_stability
#print axioms poset_stability

end KiwiLean.P6a
