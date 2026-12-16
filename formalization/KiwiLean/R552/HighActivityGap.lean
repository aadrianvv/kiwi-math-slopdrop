import KiwiLean.R552.HighActivityDiscrepancy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # High-activity slack for bounded, unequal free degrees

Every oriented free edge selected by the degree bound pays for half
of its corresponding summand in the exact local discrepancy. Thus
disjoint sites can be charged by an injection into these ordered pairs.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def boundedGapPairs (K : ℕ) (M : Finset (Sym2 V)) : Finset (Σ _ : V, V) :=
  (free M).sigma fun u => (freeNeighbors G M u).filter fun v =>
    freeDegree G M u ≤ K ∧ freeDegree G M v ≤ K ∧ freeDegree G M u ≠ freeDegree G M v

@[simp] theorem mem_boundedGapPairs (K : ℕ) (M : Finset (Sym2 V)) (u v : V) :
    (⟨u,v⟩ : Σ _ : V,V) ∈ boundedGapPairs G K M ↔
      u ∈ free M ∧ v ∈ freeNeighbors G M u ∧ freeDegree G M u ≤ K ∧
        freeDegree G M v ≤ K ∧ freeDegree G M u ≠ freeDegree G M v := by
  simp only [boundedGapPairs,Finset.mem_sigma,Finset.mem_filter]

def boundedGapCount (K : ℕ) (M : Finset (Sym2 V)) : ℝ :=
  (boundedGapPairs G K M).card

theorem boundedGapCount_eq (K : ℕ) (M : Finset (Sym2 V)) :
    boundedGapCount G K M = freeEdgeSum G M (fun u v =>
      if freeDegree G M u ≤ K ∧ freeDegree G M v ≤ K ∧
        freeDegree G M u ≠ freeDegree G M v then 1 else 0) := by
  simp only [boundedGapCount,boundedGapPairs,Finset.card_sigma,Nat.cast_sum,freeEdgeSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

private theorem raw_term_nonneg {h : ℕ → ℝ} (hh : Antitone h) (r s : ℕ) :
    0 ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1)) := by
  rcases le_total r s with h | h
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (sub_nonneg.mpr (hh (Nat.sub_le_sub_right h 1)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
      (sub_nonpos.mpr (hh (Nat.sub_le_sub_right h 1)))

private theorem raw_gap_term {D K : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {h : ℕ → ℝ} (hh : Antitone h)
    (hs : ∀ i < D, i ≤ K → a ≤ h i-h (i+1))
    {r s : ℕ} (hr : 1 ≤ r) (hs₀ : 1 ≤ s) (hrD : r ≤ D+1) (hsD : s ≤ D+1)
    (hrK : r ≤ K) (hsK : s ≤ K) (hne : r ≠ s) :
    a ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1)) := by
  have H (r s : ℕ) (hr : 1 ≤ r) (hsD : s ≤ D+1)
      (hrK : r ≤ K) (hlt : r < s) : a ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1)) := by
    have Hs := hs (r-1) (by omega) (by omega)
    rw [show r-1+1=r by omega] at Hs
    have hMon := hh (show r ≤ s-1 by omega)
    have hD' : a ≤ h (r-1)-h (s-1) := by linarith only [Hs,hMon]
    have hlt' : (r:ℝ)+1 ≤ s := by exact_mod_cast Nat.succ_le_of_lt hlt
    calc
      _ = 1*a := (one_mul _).symm
      _ ≤ ((s:ℝ)-(r:ℝ))*a := mul_le_mul_of_nonneg_right (by linarith only [hlt']) ha
      _ ≤ _ := mul_le_mul_of_nonneg_left hD' (by linarith only [hlt'])
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact H r s hr hsD hrK hlt
  · convert H s r hs₀ hrD hsK hgt using 1
    ring

theorem graphSlack_ge_boundedGap {D K : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hreg : G.IsRegularOfDegree (D+1)) (M : Finset (Sym2 V))
    {h : ℕ → ℝ} (hh : Antitone h) (hs : ∀ i < D, i ≤ K → a ≤ h i-h (i+1)) :
    (a/2)*boundedGapCount G K M ≤ graphSlack G M h := by
  apply le_trans _ (le_add_of_nonneg_left (wedgeCorrection_nonneg G (M := M) hh))
  rw [boundedGapCount_eq,degreeCorrection,show a/2 = (1/2:ℝ)*a by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [freeEdgeSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  let r := freeDegree G M u
  let s := freeDegree G M v
  have hvu : u ∈ freeNeighbors G M v := (mem_freeNeighbors G).mpr
    ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
  have hr : 1 ≤ r := Finset.card_pos.mpr ⟨v,hv⟩
  have hs₀ : 1 ≤ s := Finset.card_pos.mpr ⟨u,hvu⟩
  change a*(if r ≤ K ∧ s ≤ K ∧ r ≠ s then 1 else 0) ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1))
  by_cases he : r ≤ K ∧ s ≤ K ∧ r ≠ s
  · have heq : (if r ≤ K ∧ s ≤ K ∧ r ≠ s then (1:ℝ) else 0) = 1 := by
      split
      · rfl
      · next hNeg => exact (hNeg he).elim
    rw [heq,mul_one]
    exact raw_gap_term ha hh hs hr hs₀
      ((freeDegree_le G M u).trans_eq (hreg.degree_eq u))
      ((freeDegree_le G M v).trans_eq (hreg.degree_eq v)) he.1 he.2.1 he.2.2
  · simpa only [he,ite_false,mul_zero] using raw_term_nonneg hh r s

/-- Uniform multipliers for summing disjoint bounded-gap sites. -/
theorem highActivity_boundedGap_le {q D : ℕ} (K : ℕ)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x U : ℝ} (hU : 1 ≤ U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)/U) :
    (1/(24*U^3*((K:ℝ)+2)^4))*gibbsMean G x (boundedGapCount G K) ≤
      x*deriv (logDiscrepancy G q (D+1)) x := by
  let d : ℝ := ((D:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hU0 : 0 < U := by linarith only [hU]
  obtain ⟨h,c,hh,hc,hden,hs,hDer⟩ := exists_highActivity_slack G hn hreg hU hx hxL hxU
  let a : ℝ := 1/(2*U*d*((K:ℝ)+2)^4)
  let A : ℝ := x^2/(2*(1+x*c))
  let C := gibbsMean G x (boundedGapCount G K)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC : 0 ≤ C := gibbsMean_nonneg G hx.le (fun _ => by unfold boundedGapCount; positivity)
  have hSmall (i : ℕ) (hiD : i < D) (hiK : i ≤ K) : a ≤ h i-h (i+1) := by
    refine le_trans ?_ (hs i hiD)
    dsimp [a,d]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have hI : (i:ℝ) ≤ K := by exact_mod_cast hiK
    linarith only [hI]
  have hE := gibbsMean_mono G hx.le (f := fun M => (a/2)*boundedGapCount G K M)
    (g := fun M => graphSlack G M h)
    (fun M => graphSlack_ge_boundedGap G ha hreg M.1 hh hSmall)
  rw [gibbsMean_const_mul] at hE
  have hAS := highActivity_scaled_slope hd hU0 hx hxL hc hden (show (0:ℝ)<(K:ℝ)+2 by positivity)
  have hAS' : 1/(24*U^3*((K:ℝ)+2)^4) ≤ A*(a/2) := calc
    _ = (1/(12*U^3*((K:ℝ)+2)^4))/2 := by
      rw [div_div]
      congr 1
      ring
    _ ≤ (A*a)/2 := div_le_div_of_nonneg_right hAS (by norm_num)
    _ = _ := by ring
  calc
    _ ≤ (A*(a/2))*C := mul_le_mul_of_nonneg_right hAS' hC
    _ = A*((a/2)*C) := mul_assoc _ _ _
    _ ≤ A*gibbsMean G x (fun M => graphSlack G M h) :=
      mul_le_mul_of_nonneg_left hE (by dsimp [A]; positivity)
    _ = _ := hDer.symm

#print axioms highActivity_boundedGap_le

end KiwiLean.R552
