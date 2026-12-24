import KiwiLean.P6b.TwoPartObjective

/-! Exact arithmetic of the 17/25 residue. The integer cutoff is
stronger than the leading-order comparison: no negative shift survives,
and a nonnegative shift r has q ≤ 2+3r, not merely q ≤ 3+3r. -/
namespace KiwiLean.P6b.TwoPart.Resonance
open Deletion Extremes Finset Filter
open scoped Topology
noncomputable section

def P : ℝ := 17/25
def n (k : ℕ) := 5*k+3
def j (k : ℕ) := k+1

theorem lower : 1/2 < P := by norm_num [P]
theorem upper : P < 1 := by norm_num [P]

theorem masses : largeMass 1 P = 4/5 ∧ smallMass 1 P = 1/5 := by
  obtain ⟨_,hba,hs,hc⟩ := pair_profile lower upper
  let a := largeMass 1 P
  let b := smallMass 1 P
  have he : (a-b-3/5)*(a-b+3/5) = 0 := by
    change a+b = 1 at hs
    change a^2+b^2 = 17/25 at hc
    linear_combination 2*hc - (a+b+1)*hs
  have hh : a-b-3/5 = 0 := (mul_eq_zero.mp he).resolve_right
    (by change b < a at hba; linarith)
  unfold a b at hh
  constructor <;> linarith

theorem residue_size (k : ℕ) : (n k:ℝ) = 5*(j k:ℝ)-2 := by
  unfold n j
  push_cast
  ring

theorem residue_gap (k : ℕ) :
    (1-P)*((n k).choose 2:ℝ) - ((n k:ℝ)-2-j k)*j k = 24/25 := by
  rw [Nat.cast_choose_two,residue_size,P]
  ring

theorem residue_burden (k : ℕ) : burden P (n k) 2 (j k) = 1 := by
  have hsize : 2+j k ≤ n k := by unfold n j; omega
  rw [burden,edgeDeficit,Nat.cast_mul,Nat.cast_sub hsize,Nat.cast_add,Nat.cast_ofNat,
    ← sub_sub,residue_gap]
  norm_num

theorem target_interval (k : ℕ) :
    0 < offset P (n k) (j k) ∧ offset P (n k) (j k) < 1 := by
  let N := (n k:ℝ)
  let J := (j k:ℝ)
  let b := smallMass 1 (cap P (n k))
  let a := largeMass 1 (cap P (n k))
  have hN : 1 < N := by
    change (1:ℝ) < (n k:ℝ)
    exact_mod_cast (show 1 < n k by unfold n; omega)
  have hn := zero_lt_one.trans hN
  have hJ : 1 ≤ J := Nat.one_le_cast.mpr (by unfold j; omega)
  have he : N = 5*J-2 := residue_size k
  have hl : 1/2 < cap P (n k) :=
    lower.trans (lt_add_of_pos_right _ (div_pos (sub_pos.mpr upper) hn))
  have hu : cap P (n k) < 1 := by
    change P+(1-P)/N < 1
    have hh := (div_lt_self (sub_pos.mpr upper) hN)
    linarith
  obtain ⟨_,hba,hs,hc⟩ := pair_profile hl hu
  change a+b = 1 at hs
  change a^2+b^2 = P+(1-P)/N at hc
  change b < a at hba
  have hgap : 2*b*(1-b) = 1-(P+(1-P)/N) := by
    linear_combination -hc + (a+1-b)*hs
  have hmul : N*((1-P)/N) = 1-P := mul_div_cancel₀ _ hn.ne'
  have hcost : N*b*(N-N*b) = (1-P)*((n k).choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    change N*b*(N-N*b) = (1-P)*(N*(N-1)/2)
    linear_combination N^2/2*hgap - N/2*hmul
  have hg : N*b*(N-N*b) - (N-2-J)*J = 24/25 := by
    rw [hcost]
    exact residue_gap k
  have hb : N*b < N/2 := by
    linarith only [mul_lt_mul_of_pos_left (show b < 1/2 by linarith) hn]
  change 0 < J-N*b ∧ J-N*b < 1
  constructor
  · by_contra! h
    have H := mul_nonneg (show 0 ≤ N*b-J by linarith)
      (show 0 ≤ N-N*b-J by linarith)
    linarith only [hg,H,hJ]
  · by_contra! h
    have H := mul_nonneg (show 0 ≤ J-1-N*b by linarith)
      (show 0 ≤ N-(J-1)-N*b by linarith)
    linarith only [hg,H,hJ,he]

theorem candidate (k : ℕ) (hk : 0 < k) :
    (2,j k) ∈ candidates P (displacementCap P) (isolateCap P) (n k) := by
  obtain ⟨_,_,ha,_,hd,_⟩ := window_positive lower upper
  obtain ⟨h₁,h₂⟩ := target_interval k
  have hp := zero_lt_one.trans_le hd
  refine mem_candidates.mpr ⟨?_,?_,⟨by linarith,h₂.le.trans hd⟩,?_⟩
  · rw [isolateCap,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (div_nonneg hp.le ha.le)
  · unfold j n; omega
  · rw [residue_burden]
    unfold j; omega

theorem cutoff {k q u : ℕ}
    (h : (q,u) ∈ candidates P (displacementCap P) (isolateCap P) (n k)) :
    ∃ r : ℕ, u = j k+r ∧ q ≤ 2+3*r := by
  obtain ⟨_,hsize,_,hcost⟩ := mem_candidates.mp h
  have hu : 1 ≤ u := by omega
  have hc : burden P (n k) q u ≤ u-1 := by omega
  rw [burden,edgeDeficit,Nat.ceil_le,Nat.cast_mul,Nat.cast_sub hsize,Nat.cast_add,
    Nat.cast_sub hu,Nat.cast_one] at hc
  let N := (n k:ℝ)
  let J := (j k:ℝ)
  let r := (u:ℝ)-J
  have hN : N = 5*J-2 := residue_size k
  have hJ : 1 ≤ J := Nat.one_le_cast.mpr (by unfold j; omega)
  have hgap : (1-P)*((n k).choose 2:ℝ) - (N-2-J)*J = 24/25 := residue_gap k
  have hx : ((q:ℝ)-3-3*r)*J + r*(q+1+r) + 49/25 ≤ 0 := by
    change (1-P)*((n k).choose 2:ℝ) - (N-(q+u:ℝ))*u ≤ (u:ℝ)-1 at hc
    unfold r
    linear_combination hc - hgap + ((u:ℝ)-J)*hN
  have hju : j k ≤ u := by
    by_contra! hju
    have hs : 1 ≤ -r := by
      have hh : (u:ℝ)+1 ≤ J := by
        unfold J
        exact_mod_cast (show u+1 ≤ j k from Nat.succ_le_of_lt hju)
      unfold r
      linarith
    have hu' : 0 ≤ J+r := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) u]
    linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hu',
      mul_nonneg (sub_nonneg.mpr hs) (zero_le_one.trans hJ),
      mul_nonneg (zero_le_one.trans hs) (sub_nonneg.mpr hs)]
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hju
  refine ⟨v,hv,?_⟩
  have he : r = (v:ℝ) := by unfold r J; rw [hv,Nat.cast_add,add_sub_cancel_left]
  rw [he] at hx
  by_contra! hh
  have hq : (3:ℝ)+3*v ≤ q := by exact_mod_cast (show 3+3*v ≤ q by omega)
  linarith only [hx,mul_nonneg (sub_nonneg.mpr hq) (zero_le_one.trans hJ),
    show (0:ℝ) ≤ v*(q+1+(v:ℝ)) by positivity]

#print axioms target_interval
#print axioms candidate
#print axioms cutoff
end
end KiwiLean.P6b.TwoPart.Resonance
