import KiwiLean.S0012.SpineBlockCount
import KiwiLean.S0012.SpineBlockExtend
import KiwiLean.S0012.SpineStationarity

/-! The true path product for an arbitrary starting offset. Discarding an
initial or terminal block does not change the annealed stationary bound. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def offsetCount (D : Set Tree) (n s j : ℕ) (T : Tree) (v : Address) : ℕ :=
  blockCount D n (below T (v.take s)) (v.drop s) j

theorem offsetCount_indices (D : Set Tree) (n s j : ℕ) (T : Tree) (v : Address) :
    offsetCount D n s j T v=∑ l∈Finset.range j,if below T (v.take (s+(l+1)*n))∈D then 0 else 1 := by
  unfold offsetCount
  rw [blockCount_indices]
  apply Finset.sum_congr rfl
  intro l hl
  rw [below_below,←List.take_add]

theorem literal_offset_tilt (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (D : Set Tree) (n s j : ℕ) (t : ℝ) (ht : 0≤t) (T : Tree)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v)) :
    ∑ v∈level T (s+j*n),spinePathMass w (ENNReal.ofReal m) T v*(ENNReal.ofReal t)^(offsetCount D n s j T v)
      = ENNReal.ofReal (spineAverageReal w (tiltedBlocks w D n t j) s T) := by
  rw [sum_level_add_paths,spineAverage_ofReal_path w _ m hm hw
    (tiltedBlocks_nonnegative w hw D n t ht j) T s hP (by simpa using hSum [] (legal_nil T) s)]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hl,hh⟩:=(mem_level T s v).mp hv
  have hPv (u : Address) (hu : Legal (below T v) u) : 0<w (below (below T v) u) := by
    rw [below_below]
    exact hP _ ((legal_append T v u).mpr ⟨hh,hu⟩)
  have hSv (u : Address) (hu : Legal (below T v) u) :
      generationTestReal (below (below T v) u) n w=m^n*w (below (below T v) u) := by
    rw [below_below]
    exact hSum _ ((legal_append T v u).mpr ⟨hh,hu⟩) n
  rw [literal_tiltedBlocks_path w hw m hm D n t ht j (below T v) hPv hSv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [offsetCount,←hl,List.take_append_length,List.drop_append_length,spinePathMass_append,mul_assoc]

theorem offset_tilt_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (w f : Tree→ℝ) (hw : Measurable w) (hf : Measurable f)
    (hWp : ∀ T,0≤w T) (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hfp : ∀ T,0≤f T) (m : ℝ) (hm : 0<m) (hmean : offspringMean ν=ENNReal.ofReal m)
    (s : ℕ) (hSum : ∀ᵐ T ∂gw ν,generationTestReal T s w=m^s*w T) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    (∫⁻ T,ENNReal.ofReal (spineAverageReal w f s T) ∂Q)=∫⁻ T,ENNReal.ofReal (f T) ∂Q := by
  dsimp only
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  have hs : ∀ᵐ T ∂gw ν,(ENNReal.ofReal (w T)≠0 ∧ ENNReal.ofReal (w T)≠∞) :=
    hwp.mono fun _ h=>⟨(ENNReal.ofReal_pos.mpr h).ne',ENNReal.ofReal_ne_top⟩
  have hS : ∀ᵐ T ∂gw ν,generationTest T s (fun U=>ENNReal.ofReal (w U))=(offspringMean ν)^s*ENNReal.ofReal (w T) := by
    filter_upwards [hSum] with T ht
    unfold generationTest
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hWp _)]
    change ENNReal.ofReal (generationTestReal T s w)=_
    rw [ht,ENNReal.ofReal_mul (pow_nonneg hm.le _),ENNReal.ofReal_pow hm.le,hmean]
  have H := spine_depth_stationary ν (fun U=>ENNReal.ofReal (w U)) (fun U=>ENNReal.ofReal (f U))
    hw.ennreal_ofReal hf.ennreal_ofReal hs
    (by rw [hmean]; exact (ENNReal.ofReal_pos.mpr hm).ne') (by rw [hmean]; exact ENNReal.ofReal_ne_top) s hS
  have E : ∀ᵐ T ∂Q,ENNReal.ofReal (spineAverageReal w f s T)=
      spineAverage (fun U=>ENNReal.ofReal (w U)) (fun U=>ENNReal.ofReal (f U)) s T := by
    apply (spineLaw_ae_iff ν _ hw.ennreal_ofReal (hs.mono fun _ h=>h.1) _).mpr
    filter_upwards [hSum,hwp] with T ht hp
    have Hpos : 0<generationTestReal T s w := ht.symm ▸ mul_pos (pow_pos hm _) hp
    unfold spineAverage spineAverageReal generationTest
    simp_rw [←ENNReal.ofReal_mul (hWp _)]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>mul_nonneg (hWp _) (hfp _)),
      ←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hWp _)]
    exact ENNReal.ofReal_div_of_pos Hpos
  rw [lintegral_congr_ae E]
  exact H

#print axioms offsetCount_indices
#print axioms literal_offset_tilt
#print axioms offset_tilt_integral
end
end KiwiLean.S0012
