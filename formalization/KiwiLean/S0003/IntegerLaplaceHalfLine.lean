import KiwiLean.S0003.IntegerLaplaceUniqueness

namespace KiwiLean.S0003
open Set MeasureTheory Real
noncomputable section

/-- Two bounded continuous time reads on the actual half line agree when
all positive integer Laplace tests agree. No extension outside physical time
or independent density hypothesis is needed. -/
theorem bounded_halfline_laplace_eq {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hh : ContinuousOn h (Ici 0))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (bf : ∀ t ≥ 0, ‖f t‖ ≤ B) (bh : ∀ t ≥ 0, ‖h t‖ ≤ C)
    (hm : ∀ k : ℕ, ∫ t in Ici (0:ℝ), (exp (-t)*(f t-h t))*(exp (-t))^k=0) :
    ∀ t ≥ 0, f t = h t := by
  let g : ℝ → ℝ := fun t => f (max t 0) - h (max t 0)
  have hc : Continuous (fun t:ℝ => max t 0) := continuous_id.max continuous_const
  have hmemb : MapsTo (fun t:ℝ => max t 0) univ (Ici 0) := fun t _ => mem_Ici.mpr (le_max_right t 0)
  have gf : Continuous (fun t:ℝ => f (max t 0)) :=
    continuousOn_univ.mp (hf.comp hc.continuousOn hmemb)
  have gh : Continuous (fun t:ℝ => h (max t 0)) :=
    continuousOn_univ.mp (hh.comp hc.continuousOn hmemb)
  have gc : Continuous g := gf.sub gh
  have gb (t : ℝ) : ‖g t‖ ≤ B+C :=
    (norm_sub_le _ _).trans (add_le_add (bf _ (le_max_right _ _)) (bh _ (le_max_right _ _)))
  have gm (k : ℕ) : ∫ t in Ici (0:ℝ), (exp (-t)*g t)*(exp (-t))^k=0 := by
    calc
      _ = ∫ t in Ici (0:ℝ), (exp (-t)*(f t-h t))*(exp (-t))^k := by
        apply setIntegral_congr_fun measurableSet_Ici
        intro t ht
        simp [g,max_eq_left (show 0≤t from ht)]
      _ = 0 := hm k
  intro t ht
  have Z := bounded_continuous_integer_laplace_unique gc (add_nonneg hB hC) gb gm t ht
  exact sub_eq_zero.mp (by simpa [g,max_eq_left ht] using Z)

#print axioms bounded_halfline_laplace_eq
end
end KiwiLean.S0003
