import KiwiLean.S0012.SpineWholeRate
import KiwiLean.S0012.SpineForwardCount

/-! The two genuine exceptional path classes: high weights too often, or
avoidance of the union of high weights and the fixed local defect event. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def defectAvoidMass (w : Tree→ℝ) (m : ℝ) (A : Set Tree) (N k : ℕ) (T : Tree) : ℝ≥0∞ :=
  ∑ v∈(level T N).filter (fun v=>defectCount (fun u=>below T u∈A) v<k),
    spinePathMass w (ENNReal.ofReal m) T v

theorem defect_avoid_bound (w : Tree→ℝ) (m : ℝ) (A : Set Tree) (R a : ℝ) (ha : 0<a)
    (N k : ℕ) (hN : 0<N) (hk : (k:ℝ)≤a*(N:ℝ)/8) (T : Tree) :
    defectAvoidMass w m A N k T≤
      highVisitMass w m R (a/8) N T+wholeAvoidMass w m ({U|w U≤R}∩Aᶜ) N (a/2) T := by
  let V:=level T N
  let C:=V.filter fun v=>defectCount (fun u=>below T u∈A) v<k
  let H:=V.filter fun v=>(a/8)*((N+1:ℕ):ℝ)≤(((Finset.range (N+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ)
  let L:=V.filter fun v=>(outsideCount ({U|w U≤R}∩Aᶜ) T v:ℝ)≤(a/2)*(N:ℝ)
  let F (v : Address):=spinePathMass w (ENNReal.ofReal m) T v
  have sub : C⊆H∪L := by
    intro v hv
    have Hlv := (mem_level T N v).mp (Finset.mem_filter.mp hv).1
    have hc : defectCount (fun u=>below T u∈A) v<k := (Finset.mem_filter.mp hv).2
    by_cases h : v∈H
    · exact Finset.mem_union.mpr (Or.inl h)
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_filter.mp hv).1,?_⟩
      have hh : (((Finset.range (N+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ) <
        (a/8)*((N+1:ℕ):ℝ) := by
        apply lt_of_not_ge
        intro ht; exact h (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,ht⟩)
      have hd : (defectCount (fun u=>below T u∈A) v:ℝ)<k := by exact_mod_cast hc
      have I := low_good_implies_low_outside A w R T v
      rw [Hlv.1] at I
      have IR : (outsideCount ({U|w U≤R}∩Aᶜ) T v:ℝ)≤
        (defectCount (fun u=>below T u∈A) v:ℝ)+(((Finset.range (N+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ) := by
        have Hnat : outsideCount ({U|w U≤R}∩Aᶜ) T v≤
            defectCount (fun u=>below T u∈A) v+((Finset.range (N+1)).filter (fun j=>R<(reverseWeights w T v).getD j 0)).card := by
          unfold outsideCount
          rw [Hlv.1]
          convert I using 1
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : below T (v.take k)∈({U|w U≤R}∩Aᶜ) <;> simp [h]
        exact_mod_cast Hnat
      push_cast at hh
      have hN' : (1:ℝ)≤N := by exact_mod_cast hN
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hN')]
  change (∑ v∈C,F v)≤(∑ v∈H,F v)+(∑ v∈L,F v)
  calc
    _ ≤ ∑ v∈H∪L,F v := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>bot_le)
    _ = (∑ v∈H,F v)+(∑ v∈L\H,F v) := by
      rw [←Finset.union_sdiff_self_eq_union,Finset.sum_union]
      exact Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _=>bot_le)) _

#print axioms defect_avoid_bound
end
end KiwiLean.S0012
