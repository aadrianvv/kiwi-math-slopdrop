import KiwiLean.S0012.BoundaryMetric
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic

/-! A mass distribution theorem on the actual exponential boundary metric.
This handles arbitrary Hausdorff covers, not just cylindrical covers. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical
noncomputable section

private theorem dist_ne_exp {x y : BoundaryRay} (h : x ≠ y) :
    dist x y = Real.exp (-(PiNat.firstDiff x.seq y.seq : ℝ)) := by
  change rayDist x y = _
  simp [rayDist,h]

private theorem exp_scale_power (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (ENNReal.ofReal (Real.exp (-(n:ℝ)))) ^ s = ENNReal.ofReal (Real.exp (-s*(n:ℝ))) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hs, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

/-- Every nonsubsingleton set of rays has a largest pair-distance and lies
in an actual cylinder of precisely that diameter around each of its points. -/
theorem raySet_exact_diameter (A : Set BoundaryRay) (hA : ¬ A.Subsingleton) :
    ∃ n : ℕ, Metric.ediam A = ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ x∈A, A ⊆ rayCylinder x n := by
  have hex : ∃ n : ℕ, ∃ x∈A, ∃ y∈A, x≠y ∧ PiNat.firstDiff x.seq y.seq=n := by
    push Not at hA
    obtain ⟨x,hx,y,hy,hn⟩ := hA
    exact ⟨_,x,hx,y,hy,hn,rfl⟩
  let n := Nat.find hex
  obtain ⟨x,hx,y,hy,hxy,he⟩ := Nat.find_spec hex
  have pairBound (u v : BoundaryRay) (hu : u∈A) (hv : v∈A) : dist u v ≤ Real.exp (-(n:ℝ)) := by
    by_cases h : u=v
    · subst v; simp [Real.exp_nonneg]
    rw [dist_ne_exp h,Real.exp_le_exp,neg_le_neg_iff]
    exact_mod_cast Nat.find_min' hex ⟨u,hu,v,hv,h,rfl⟩
  refine ⟨n,le_antisymm ?_ ?_,?_⟩
  · apply Metric.ediam_le
    intro u hu v hv
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (pairBound u v hu hv)
  · have H := Metric.edist_le_ediam_of_mem hx hy
    rw [edist_dist,dist_ne_exp hxy,he] at H
    exact H
  · intro u hu v hv
    exact (mem_rayCylinder_iff u v n).mpr (pairBound v u hv hu)

/-- Finite positive-exponent cylinder bound forces absence of atoms on good rays. -/
theorem no_atom_of_cylinder_bound (μ : Measure BoundaryRay) (s : ℝ) (hs : 0<s)
    (x : BoundaryRay) (N : ℕ)
    (h : ∀ n≥N, μ (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ)))) :
    μ {x} = 0 := by
  have bound : ∀ᶠ n : ℕ in atTop, μ {x} ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ))) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (measure_mono (by intro y hy; have e : y=x := hy; subst y; simp [rayCylinder])).trans (h n hn)
  have t : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-s*(n:ℝ)))) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => -s*(n:ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hs)
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp H)
  exact le_antisymm (ge_of_tendsto t bound) bot_le

/-- Restricted mass is bounded by the true Hausdorff measure, including
covers by arbitrary sets with small diameter. -/
theorem mass_distribution_on_good (μ : Measure BoundaryRay) (s : ℝ) (hs : 0<s)
    (G : Set BoundaryRay) (hG : MeasurableSet G) (N : ℕ)
    (h : ∀ x∈G, ∀ n≥N, μ (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ)))) :
    μ.restrict G ≤ μH[s] := by
  apply Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (Real.exp (-(N:ℝ)))) (by positivity)
  intro A hA
  have hR : μ.restrict G A ≤ μ (A∩G) := by rw [Measure.restrict_apply' hG]
  by_cases hem : (A∩G).Nonempty
  · obtain ⟨x,hx⟩ := hem
    have diamMon : Metric.ediam (A∩G) ≤ Metric.ediam A := Metric.ediam_mono inter_subset_left
    by_cases hsub : (A∩G).Subsingleton
    · have hsingle : A∩G ⊆ {x} := fun y hy => hsub hy hx
      have z := no_atom_of_cylinder_bound μ s hs x N (h x hx.2)
      exact (hR.trans ((measure_mono hsingle).trans_eq z)).trans (by positivity)
    · obtain ⟨n,hn,hcone⟩ := raySet_exact_diameter (A∩G) hsub
      have H : ENNReal.ofReal (Real.exp (-(n:ℝ))) ≤ ENNReal.ofReal (Real.exp (-(N:ℝ))) :=
        (hn.symm.trans_le diamMon).trans hA
      have hN : N≤n := by
        have k := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp H
        rw [Real.exp_le_exp,neg_le_neg_iff] at k
        exact_mod_cast k
      calc
        μ.restrict G A ≤ μ (A∩G) := hR
        _ ≤ μ (rayCylinder x n) := measure_mono (hcone x hx)
        _ ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ))) := h x hx.2 n hN
        _ = (Metric.ediam (A∩G))^s := by rw [hn,exp_scale_power s hs.le]
        _ ≤ (Metric.ediam A)^s := ENNReal.rpow_le_rpow diamMon hs.le
  · have he := not_nonempty_iff_eq_empty.mp hem
    rw [he,measure_empty] at hR
    exact hR.trans (by positivity)

/-- Every Borel full-mass set has dimension at least the certified good
exponent. No assertion about lower dimension of arbitrary positive-mass sets. -/
theorem full_mass_dim_lower (μ : Measure BoundaryRay) [IsProbabilityMeasure μ]
    (s : ℝ≥0) (hs : 0<s) (G : Set BoundaryRay) (hG : MeasurableSet G) (hpos : μ G>0) (N : ℕ)
    (h : ∀ x∈G, ∀ n≥N, μ (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-(s:ℝ)*(n:ℝ))))
    (B : Set BoundaryRay) (hB : MeasurableSet B) (hfull : μ Bᶜ=0) :
    (s:ℝ≥0∞) ≤ dimH B := by
  have dom := mass_distribution_on_good μ s (by exact_mod_cast hs) G hG N h
  have hp : μ.restrict G B > 0 := by
    rw [Measure.restrict_apply hB]
    calc
      0 < μ G := hpos
      _ = μ (B∩G) := by
        apply le_antisymm _ (measure_mono inter_subset_right)
        have q : G ⊆ (B∩G) ∪ Bᶜ := by intro x hx; by_cases hb : x∈B <;> simp [hx,hb]
        exact (measure_mono q).trans ((measure_union_le _ _).trans_eq (by rw [hfull,add_zero]))
  have hnon : μH[(s:ℝ)] B ≠ 0 := ne_of_gt (hp.trans_le (Measure.le_iff'.mp dom B))
  exact le_dimH_of_hausdorffMeasure_ne_zero hnon

#print axioms raySet_exact_diameter
#print axioms mass_distribution_on_good
#print axioms full_mass_dim_lower
end
end KiwiLean.S0012
