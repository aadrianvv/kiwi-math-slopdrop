import KiwiLean.R404.DyadicPivotalCount
import KiwiLean.R404.TriangularCircularBandCount
import KiwiLean.R404.TriangularPivotalProducts

/-! # The two weighted sums in the circular Russo estimate

Counting the outer bands by their Euclidean depth is essential:
the O(r l) site count and the two arm factors give depth^{-15/16},
leaving the positive dyadic margin 1/16. The bulk box count gives
distance^{-5/4}. Both sums are now performed at the right power. -/

namespace KiwiLean.R404.Triangular.Pivotal

open Set Real
open scoped BigOperators Classical
noncomputable section

def cutoffDepth (r : ℝ) (x : Site) : ℝ := max 1 (r-euclideanRadius x)
def bulkDistance (x : Site) : ℝ := 1+(latticeDist 0 x:ℝ)

def bulkSumConstant : ℝ := 9*dyadicCountConstant (5/4) 2*(3:ℝ)^(3/4:ℝ)
def outerSumConstant : ℝ := 440*dyadicCountConstant (15/16) 1

theorem bulkSumConstant_pos : 0<bulkSumConstant := by
  unfold bulkSumConstant
  exact mul_pos (mul_pos (by norm_num) (dyadicCountConstant_pos (a:=5/4) (b:=2) (by norm_num)))
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3) (3/4))

theorem outerSumConstant_pos : 0<outerSumConstant :=
  mul_pos (by norm_num) (dyadicCountConstant_pos (by norm_num))

theorem cutoff_ncard_le {U : Set Site} {r : ℝ} (hr : 4≤r) (hU : U⊆euclideanRussoDisk r) :
    (U.ncard:ℝ)≤36*r^2 := by
  let c : ℕ := ⌈2*(r+1)⌉₊
  have sub : U⊆boxAround 0 c := by
    intro x hx
    have hi : euclideanRadius x<r+1 := hU hx
    have ceil : 2*(r+1)≤(c:ℝ) := Nat.le_ceil _
    have hi' : (siteRadius x:ℝ)≤(c:ℝ) := by
      linarith only [hi,ceil,latticeRadius_le_twice_euclidean x]
    simpa [boxAround,latticeDist] using (show siteRadius x≤c by exact_mod_cast hi')
  have card := Set.ncard_le_ncard sub (finite_boxAround 0 c)
  rw [ncard_boxAround] at card
  have hc : (U.ncard:ℝ)≤(2*(c:ℝ)+1)^2 := by exact_mod_cast card
  have cUp : 2*(c:ℝ)+1≤6*r := by
    have lt : (c:ℝ)<2*(r+1)+1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [lt,hr]
  calc
    _ ≤ _ := hc
    _ ≤ (6*r)^2 := pow_le_pow_left₀ (by positivity) cUp _
    _ = _ := by ring

theorem cutoffDepth_count {A : Finset Site} {r L : ℝ} (hr : 4≤r) (l : 1≤L)
    (hA : (A : Set Site)⊆euclideanRussoDisk r) :
    ((A.filter fun x => cutoffDepth r x<L).card:ℝ)≤(440*r)*L := by
  let F := A.filter fun x => cutoffDepth r x<L
  by_cases small : L≤r/4
  · have sub : (F : Set Site)⊆circularBand (r-L) (L+1) := by
      intro x hx
      obtain ⟨ha,h⟩ := Finset.mem_filter.mp hx
      have low : r-euclideanRadius x<L := (le_max_right _ _).trans_lt h
      have high : euclideanRadius x<r+1 := hA ha
      exact ⟨by linarith only [low],by linarith only [high]⟩
    have fin := finite_circularBand (r-L) (L+1)
    have card := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset] at card
    have C : (F.card:ℝ)≤((circularBand (r-L) (L+1)).ncard:ℝ) := by exact_mod_cast card
    have B := circularBand_ncard_real_le (r:=r-L) (w:=L+1) (by linarith only [small,hr])
      (by linarith only [l]) (by linarith only [small,hr])
    have m : (r-L)*(L+1)≤r*(2*L) := mul_le_mul (by linarith only [l])
      (by linarith only [l]) (by linarith only [l]) (by linarith only [hr])
    nlinarith only [C,B,m]
  · have sub : (F : Set Site)⊆euclideanRussoDisk r := fun _ h => hA (Finset.mem_filter.mp h).1
    have h := cutoff_ncard_le hr sub
    rw [Set.ncard_coe_finset] at h
    have b : r≤4*L := by linarith only [lt_of_not_ge small]
    have m := mul_le_mul_of_nonneg_left b (by linarith only [hr] : 0≤r)
    nlinarith only [h,m,show 0≤r*L from mul_nonneg (by linarith only [hr]) (by linarith only [l])]

theorem bulkDistance_count (A : Finset Site) {L : ℝ} (l : 1≤L) :
    ((A.filter fun x => bulkDistance x<L).card:ℝ)≤9*L^2 := by
  let F := A.filter fun x => bulkDistance x<L
  let c : ℕ := ⌊L⌋₊
  have sub : (F : Set Site)⊆boxAround 0 c := by
    intro x hx
    have h : bulkDistance x<L := (Finset.mem_filter.mp hx).2
    exact (Nat.le_floor_iff (by linarith only [l])).mpr (by unfold bulkDistance at h;linarith only [h])
  have card := Set.ncard_le_ncard sub (finite_boxAround 0 c)
  rw [Set.ncard_coe_finset,ncard_boxAround] at card
  have hc : (F.card:ℝ)≤(2*(c:ℝ)+1)^2 := by exact_mod_cast card
  have cUp : 2*(c:ℝ)+1≤3*L := by
    have le : (c:ℝ)≤L := Nat.floor_le (by linarith only [l])
    linarith only [l,le]
  calc
    _ ≤ _ := hc
    _ ≤ (3*L)^2 := pow_le_pow_left₀ (by positivity) cUp _
    _ = _ := by ring

theorem bulk_weight_sum {A : Finset Site} {r : ℝ} (hr : 4≤r)
    (hA : (A : Set Site)⊆euclideanRussoDisk r) :
    (∑ x∈A, (bulkDistance x)^(-(5/4:ℝ)))≤bulkSumConstant*r^(3/4:ℝ) := by
  have bounds (x : Site) (hx : x∈A) : 1≤bulkDistance x ∧ bulkDistance x≤3*r := by
    have R : euclideanRadius x<r+1 := hA hx
    have K : (latticeDist 0 x:ℝ)≤2*euclideanRadius x := by
      simpa only [latticeDist,sub_zero] using latticeRadius_le_twice_euclidean x
    unfold bulkDistance
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by linarith only [hr,R,K]⟩
  have h := dyadic_weight_sum A bulkDistance (a:=5/4) (b:=2) (C:=9) (R:=3*r)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) bounds
    (fun L h₁ _h₂ => by simpa only [Real.rpow_two] using bulkDistance_count A (L:=L) h₁)
  norm_num at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by linarith only [hr]),← mul_assoc] at h
  simpa only [bulkSumConstant] using h

theorem outer_weight_sum {A : Finset Site} {r : ℝ} (hr : 4≤r)
    (hA : (A : Set Site)⊆euclideanRussoDisk r) :
    (∑ x∈A, (cutoffDepth r x)^(-(15/16:ℝ)))≤outerSumConstant*r^(17/16:ℝ) := by
  have bounds (x : Site) (_hx : x∈A) : 1≤cutoffDepth r x ∧ cutoffDepth r x≤r := by
    exact ⟨le_max_left _ _,max_le (by linarith only [hr]) (sub_le_self _ (norm_nonneg _))⟩
  have h := dyadic_weight_sum A (cutoffDepth r) (a:=15/16) (b:=1) (C:=440*r) (R:=r)
    (by norm_num) (by norm_num) (by positivity) (by linarith) bounds
    (fun L h₁ _h₂ => by simpa only [Real.rpow_one] using cutoffDepth_count hr h₁ hA)
  norm_num at h
  change _ ≤ (440*r)*dyadicCountConstant (15/16) 1*r^(1/16:ℝ) at h
  have eq : r*r^(1/16:ℝ)=r^(17/16:ℝ) := by
    conv_lhs => lhs;rw [← Real.rpow_one r]
    rw [← Real.rpow_add (by linarith only [hr] : 0<r)]
    congr 1
    norm_num
  calc
    _ ≤ _ := h
    _ = 440*dyadicCountConstant (15/16) 1*(r*r^(1/16:ℝ)) := by ring
    _ = _ := by rw [eq];rfl

theorem sum_from_shell_pointwise {A : Finset Site} {r K : ℝ} (hr : 4≤r) (hk : 0≤K)
    (hA : (A : Set Site)⊆euclideanRussoDisk r) (v : Site → ℝ)
    (h : ∀ x∈A, v x≤K*(r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ)) +
      r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ)))) :
    (∑ x∈A, v x)≤K*(bulkSumConstant+outerSumConstant)*r^(3/4-armExponent) := by
  have r0 : 0<r := by linarith only [hr]
  have e₁ : r^(-armExponent)*r^(3/4:ℝ)=r^(3/4-armExponent) := by
    rw [← Real.rpow_add r0]
    congr 1
    ring
  have e₂ : r^(-armExponent-5/16)*r^(17/16:ℝ)=r^(3/4-armExponent) := by
    rw [← Real.rpow_add r0]
    congr 1
    ring
  calc
    _ ≤ ∑ x∈A, K*(r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ)) +
        r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ))) := Finset.sum_le_sum h
    _ = K*(r^(-armExponent)*(∑ x∈A, (bulkDistance x)^(-(5/4:ℝ))) +
        r^(-armExponent-5/16)*(∑ x∈A, (cutoffDepth r x)^(-(15/16:ℝ)))) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ K*(r^(-armExponent)*(bulkSumConstant*r^(3/4:ℝ)) +
        r^(-armExponent-5/16)*(outerSumConstant*r^(17/16:ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (bulk_weight_sum hr hA) (Real.rpow_nonneg r0.le _))
          (mul_le_mul_of_nonneg_left (outer_weight_sum hr hA) (Real.rpow_nonneg r0.le _))) hk
    _ = K*(bulkSumConstant*(r^(-armExponent)*r^(3/4:ℝ)) +
        outerSumConstant*(r^(-armExponent-5/16)*r^(17/16:ℝ))) := by ring
    _ = _ := by rw [e₁,e₂];ring

#print axioms cutoffDepth_count
#print axioms sum_from_shell_pointwise

end
end KiwiLean.R404.Triangular.Pivotal

