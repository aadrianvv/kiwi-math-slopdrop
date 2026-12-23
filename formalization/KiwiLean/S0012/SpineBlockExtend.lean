import KiwiLean.S0012.SpineBlockPaths

/-! Literal path mass extends consistently to deeper finite generations.
These identities also justify sums with ignored prefix or suffix blocks. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem spine_mass_sum_one (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (T : Tree) (n : ℕ) (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : generationTestReal T n w=m^n*w T) :
    ∑ v∈level T n,spinePathMass w (ENNReal.ofReal m) T v=1 := by
  have H := spineAverage_ofReal_path w (fun _=>1) m hm hw (fun _=>by norm_num) T n hP hSum
  have ht : 0<w T := by simpa using hP [] (legal_nil T)
  have he : spineAverageReal w (fun _=>1) n T=1 := by
    unfold spineAverageReal
    simp only [mul_one,hSum]
    exact div_self (mul_ne_zero (pow_ne_zero _ hm.ne') ht.ne')
  simpa [he] using H.symm

theorem spine_path_extend_test (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (T : Tree) (n k : ℕ) (F : Address→ℝ≥0∞)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ v,Legal T v→generationTestReal (below T v) k w=m^k*w (below T v)) :
    ∑ v∈level T (n+k),spinePathMass w (ENNReal.ofReal m) T v*F (v.take n)=
       ∑ v∈level T n,spinePathMass w (ENNReal.ofReal m) T v*F v := by
  rw [sum_level_add_paths]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hl,hh⟩:=(mem_level T n v).mp hv
  have hPv (u : Address) (hu : Legal (below T v) u) : 0<w (below (below T v) u) := by
    rw [below_below]
    exact hP _ ((legal_append T v u).mpr ⟨hh,hu⟩)
  have h1:=spine_mass_sum_one w hw m hm (below T v) k hPv (hSum v hh)
  have e (u : Address) : (v++u).take n=v := by rw [←hl,List.take_append_length]
  simp_rw [spinePathMass_append,e]
  calc
    _ = ∑ u∈level (below T v) k,(spinePathMass w (ENNReal.ofReal m) T v*F v)*spinePathMass w (ENNReal.ofReal m) (below T v) u := by
      apply Finset.sum_congr rfl; intro u _; ac_rfl
    _ = _ := by rw [←Finset.mul_sum,h1,mul_one]

#print axioms spine_mass_sum_one
#print axioms spine_path_extend_test
end
end KiwiLean.S0012
