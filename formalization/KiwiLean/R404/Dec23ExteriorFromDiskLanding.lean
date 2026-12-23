import KiwiLean.R404.Dec23ExteriorFromLanded
import KiwiLean.R404.Dec23NolinOneScalePrior
/-! An arm-separation formulation of the exterior prior. Its only
off-critical geometric input is a comparison of the probability of
four individually landed arms on a still-good board to the ordinary
critical ordered rhombus four-arm event. Neither a characteristic
product, an invented normalization constant, nor a crossing-length
estimate is part of the hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

theorem outside_from_critical_disk_and_landing {T:ℝ→Set Site}{C d:ℝ}(disk:Clock.DiskInput T C d)
    {k:ℝ}(kp:0<k){m₀:ℕ}
    (separate:∀m:ℕ,0<m → m₀≤m → ∀q:Icc (0:ℝ) 1,q<critical →
      (∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) → ∀i:Fin m×Fin m,
      k*weight critical alternatingFour 0 m ≤
        (siteLaw q).real (landed (4*m) (island m i).val)) : OffCriticalCrossingDecay := by
  obtain ⟨a,ap,hm⟩:=critical_ordered_lower_of_disk disk
  obtain ⟨M,lo⟩:=eventually_atTop.1 hm
  refine outside_decay_from_landed_bulk (a:=k*a) (mul_pos kp ap) (m₀:=max m₀ M) ?_
  intro m mp mk q qc good i
  have large:=lo m ((le_max_right m₀ M).trans mk)
  have hpos:0<(m:ℝ):=by exact_mod_cast mp
  rw [←div_le_iff₀ (Real.rpow_pos_of_pos hpos (5/4:ℝ))] at large
  rw [Real.rpow_neg hpos.le]
  have eq:(k*a)*((m:ℝ)^(5/4:ℝ))⁻¹ = k*(a/(m:ℝ)^(5/4:ℝ)):=by ring
  exact eq.le.trans ((mul_le_mul_of_nonneg_left large kp.le).trans (separate m mp ((le_max_left m₀ M).trans mk) q qc good i))

#print axioms outside_from_critical_disk_and_landing
end KiwiLean.R404.Triangular.Nolin