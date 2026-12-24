import KiwiLean.S0012.SpineOffsetMeasurable
import KiwiLean.S0012.SpineResidueCount

/-! A union bound over all offsets converts block avoidance to full path
avoidance without requiring the spacing to be chosen before the high-W cutoff. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def outsideCount (D : Set Tree) (T : Tree) (v : Address) : ℕ :=
  ∑ k∈Finset.range v.length,if below T (v.take k)∈D then 0 else 1

def wholeAvoidMass (w : Tree→ℝ) (m : ℝ) (D : Set Tree) (N : ℕ) (b : ℝ) (T : Tree) : ℝ≥0∞ :=
  ∑ v∈(level T N).filter (fun v=>(outsideCount D T v:ℝ)≤b*(N:ℝ)),
    spinePathMass w (ENNReal.ofReal m) T v

theorem offsetCount_take (D : Set Tree) (n s j : ℕ) (T : Tree) (v : Address) :
    offsetCount D n s j T (v.take (s+j*n))=offsetCount D n s j T v := by
  simp_rw [offsetCount_indices]
  apply Finset.sum_congr rfl
  intro l hl
  have h : s+(l+1)*n≤s+j*n := Nat.add_le_add_left (Nat.mul_le_mul_right n (Finset.mem_range.mp hl)) _
  rw [List.take_take,min_eq_left h]

theorem whole_avoid_union (w : Tree→ℝ) (hWp : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (D : Set Tree) (n j N : ℕ) (hn : 0<n) (hN : (j+1)*n≤N)
    (a b : ℝ) (hb : b*(N:ℝ)≤a*(j:ℝ)*(n:ℝ)) (T : Tree)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v)) :
    wholeAvoidMass w m D N b T≤∑ s∈Finset.range n,offsetAvoidMass w m D n s j a T := by
  let V:=level T N
  let A:=V.filter fun v=>(outsideCount D T v:ℝ)≤b*(N:ℝ)
  let mass (v : Address):=spinePathMass w (ENNReal.ofReal m) T v
  have H (v : Address) (hv : v∈A) :
      mass v≤∑ s∈Finset.range n,if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then mass v else 0 := by
    obtain ⟨hl,hh⟩:= (mem_level T N v).mp (Finset.mem_filter.mp hv).1
    have HN : (j+1)*n≤v.length := by simpa [hl] using hN
    have hC : (outsideCount D T v:ℝ)≤a*(j:ℝ)*(n:ℝ) := (Finset.mem_filter.mp hv).2.trans hb
    obtain ⟨s,hs,h⟩:=some_low_residue D n j hn T v HN a hC
    have J := Finset.single_le_sum (f:=fun s=>if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then mass v else 0)
      (fun _ _=>bot_le) (Finset.mem_range.mpr hs)
    simpa [h] using J
  have E (s : ℕ) (hs : s∈Finset.range n) :
      (∑ v∈V,if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then mass v else 0) =
        offsetAvoidMass w m D n s j a T := by
    let k:=s+j*n
    have hk : k≤N := by
      have hh:=Finset.mem_range.mp hs
      unfold k
      rw [Nat.succ_mul] at hN
      omega
    let F (v : Address) := if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then (1:ℝ≥0∞) else 0
    have e (v : Address) : F (v.take k)=F v := by
      unfold F k
      rw [offsetCount_take]
    have HH:=spine_path_extend_test w hWp m hm T k (N-k) F hP (fun v hv=>hSum v hv (N-k))
    rw [Nat.add_sub_of_le hk] at HH
    simp_rw [e] at HH
    unfold offsetAvoidMass
    rw [Finset.sum_filter]
    simpa only [V,F,mass,mul_ite,mul_one,mul_zero] using HH
  change (∑ v∈A,mass v)≤_
  calc
    _ ≤ ∑ v∈A,∑ s∈Finset.range n,if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then mass v else 0 := Finset.sum_le_sum H
    _ ≤ ∑ v∈V,∑ s∈Finset.range n,if (offsetCount D n s j T v:ℝ)≤a*(j:ℝ) then mass v else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>bot_le)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl E

#print axioms offsetCount_take
#print axioms whole_avoid_union
end
end KiwiLean.S0012
