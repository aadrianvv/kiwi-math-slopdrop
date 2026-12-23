import KiwiLean.S0012.SpineBlockPaths
import KiwiLean.S0012.SpineTiltedOperator

/-! Literal block endpoint count, whose tilted mass agrees exactly with
the recursively computed finite block average. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def blockCount (D : Set Tree) (n : ℕ) (T : Tree) (v : Address) : ℕ→ℕ
  | 0 => 0
  | j+1 => (if below T (v.take n)∈D then 0 else 1)+blockCount D n (below T (v.take n)) (v.drop n) j

theorem blockCount_append (D : Set Tree) (n j : ℕ) (T : Tree) (v u : Address)
    (hv : v.length=n) :
    blockCount D n T (v++u) (j+1)=(if below T v∈D then 0 else 1)+blockCount D n (below T v) u j := by
  rw [blockCount,←hv,List.take_append_length,List.drop_append_length]

theorem blockCount_indices (D : Set Tree) (n j : ℕ) (T : Tree) (v : Address) :
    blockCount D n T v j = ∑ l∈Finset.range j,if below T (v.take ((l+1)*n))∈D then 0 else 1 := by
  induction j generalizing T v with
  | zero => simp [blockCount]
  | succ j ih =>
    rw [blockCount,ih,Finset.sum_range_succ']
    rw [add_comm]
    simp only [zero_add,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have e : v.take n ++ (v.drop n).take ((l+1)*n)=v.take ((l+1+1)*n) := by
      rw [←List.take_add]
      congr 1
      ring
    rw [below_below,e]

theorem tiltedBlocks_nonnegative (w : Tree→ℝ) (hw : ∀ T,0≤w T) (D : Set Tree)
    (n : ℕ) (t : ℝ) (ht : 0≤t) (j : ℕ) (T : Tree) :
    0≤tiltedBlocks w D n t j T := by
  induction j generalizing T with
  | zero => simp [tiltedBlocks]
  | succ j ih =>
    unfold tiltedBlocks tiltedBlock spineAverageReal generationTestReal
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro v hv
      apply mul_nonneg (hw _)
      by_cases h : below T v∈D
      · simpa [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ih (below T v)
      · simpa [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using mul_nonneg ht (ih (below T v))
    · exact Finset.sum_nonneg fun v _=>hw _

theorem literal_tiltedBlocks_path (w : Tree→ℝ) (hWp : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (D : Set Tree) (n : ℕ) (t : ℝ) (ht : 0≤t) (j : ℕ) (T : Tree)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ v,Legal T v→generationTestReal (below T v) n w=m^n*w (below T v)) :
    ENNReal.ofReal (tiltedBlocks w D n t j T)=
      ∑ v∈level T (j*n),spinePathMass w (ENNReal.ofReal m) T v*(ENNReal.ofReal t)^(blockCount D n T v j) := by
  induction j generalizing T with
  | zero => simp [tiltedBlocks,blockCount,spinePathMass,level]
  | succ j ih =>
    rw [Nat.succ_mul,add_comm (j*n),sum_level_add_paths]
    change ENNReal.ofReal (spineAverageReal w (D.indicator (tiltedBlocks w D n t j)+t • Dᶜ.indicator (tiltedBlocks w D n t j)) n T)=_
    have hG (U : Tree) : 0≤(D.indicator (tiltedBlocks w D n t j)+t • Dᶜ.indicator (tiltedBlocks w D n t j)) U := by
      by_cases h : U∈D
      · simpa [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using tiltedBlocks_nonnegative w hWp D n t ht j U
      · simpa [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using mul_nonneg ht (tiltedBlocks_nonnegative w hWp D n t ht j U)
    rw [spineAverage_ofReal_path w _ m hm hWp hG T n hP (by simpa using hSum [] (legal_nil T))]
    apply Finset.sum_congr rfl
    intro v hv
    have hl := (mem_level T n v).mp hv
    have hPv (u : Address) (hu : Legal (below T v) u) : 0<w (below (below T v) u) := by
      rw [below_below]
      exact hP _ ((legal_append T v u).mpr ⟨hl.2,hu⟩)
    have hSv (u : Address) (hu : Legal (below T v) u) :
        generationTestReal (below (below T v) u) n w=m^n*w (below (below T v) u) := by
      rw [below_below]
      exact hSum _ ((legal_append T v u).mpr ⟨hl.2,hu⟩)
    have I:=ih (below T v) hPv hSv
    have E : ENNReal.ofReal ((D.indicator (tiltedBlocks w D n t j)+t • Dᶜ.indicator (tiltedBlocks w D n t j)) (below T v))=
      (ENNReal.ofReal t)^(if below T v∈D then 0 else 1)*ENNReal.ofReal (tiltedBlocks w D n t j (below T v)) := by
      by_cases h : below T v∈D
      · simp [h]
      · simp [h,Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul ht]
    rw [E,I,←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [spinePathMass_append,blockCount_append D n j T v u hl.1,pow_add]
    ac_rfl

#print axioms blockCount_indices
#print axioms literal_tiltedBlocks_path
end
end KiwiLean.S0012
