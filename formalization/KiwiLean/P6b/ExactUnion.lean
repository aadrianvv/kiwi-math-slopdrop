import KiwiLean.P6b.ExactMinor
import KiwiLean.P6b.ExactProjection

/-! The union over ordered pairs of chains. Uniformity is used
separately for each pair and never as an independence assumption. -/
namespace KiwiLean.P6b.Exact
open Finset Filter
open scoped Topology
noncomputable section

variable {s t u v d : ℕ}

theorem minor_subset (s t d : ℕ) : minorFailures s t d ⊆ shuffles s t := by
  intro X hx
  simp only [minorFailures,mem_union,mem_biUnion,mem_failed] at hx
  rcases hx with ((⟨_,_,h,_⟩|⟨_,_,h,_⟩)|⟨_,_,h,_⟩) <;> exact h

theorem minor_ratio (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s)
    (hT : t ≤ min u v) (hS : s ≤ max u v) (hsmall : 16*d ≤ s) :
    ((minorFailures u v d).card:ℝ)/(shuffles u v).card ≤
    (258*d/(s:ℝ))*violation s t d := by
  let S := max u v
  let T := min u v
  have he : (shuffles u v).card = (S+T).choose S := by
    rw [card_shuffles]
    unfold S T
    rcases le_total u v with h|h
    · rw [max_eq_right h,min_eq_left h,Nat.add_comm v u]
      exact Nat.choose_symm_add
    · rw [max_eq_left h,min_eq_right h]
  have hTS : T ≤ S := (min_le_left _ _).trans (le_max_left _ _)
  have hbest := (violation_optimal hd ht hs (show t ≤ min S T by rwa [min_eq_right hTS])
    (show s ≤ max S T by rwa [max_eq_left hTS])).1
  have hn := minor_count hd (ht.trans (hT.trans (min_le_left _ _)))
    (ht.trans (hT.trans (min_le_right _ _))) (le_max_left u v) (le_max_right u v)
    (hsmall.trans hS)
  have hb : ((minorFailures u v d).card:ℝ) * s ≤
      258*(d:ℝ)*((S+d-1).choose (d-1):ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_right _ hS).trans hn
  have hp : 0 < ((S+T).choose S:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbest
    (show 0 ≤ 258*d/(s:ℝ) by positivity))
  rw [he,violation,← mul_div_assoc,div_le_div_iff_of_pos_right hp,
    div_mul_eq_mul_div,le_div_iff₀ hsp]
  exact hb

variable {X I : Type} [Fintype X] [LinearOrder X] [Fintype I] [DecidableEq I]
  {m : I → ℕ} {a b : I}

theorem observed_weight (X : Type) [Fintype X] [LinearOrder X] (hab : a ≠ b)
    {A : Finset (Finset ℕ)} (hA : A ⊆ shuffles (m a) (m b)) :
    ((observed X m a b A).card:ℝ) =
    (words X m).card * ((A.card:ℝ)/(shuffles (m a) (m b)).card) := by
  have hn : 0 < ((shuffles (m a) (m b)).card:ℝ) := by
    rw [card_shuffles]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [← mul_div_assoc,eq_div_iff hn.ne']
  exact_mod_cast uniform_slots X hab hA

def minorUnion (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ) (d : ℕ) :=
  (univ : Finset I).offDiag.biUnion fun z ↦
    observed X m z.1 z.2 (minorFailures (m z.1) (m z.2) d)

def LeastPair (m : I → ℕ) (s t : ℕ) : Prop :=
  ∀ a b, a ≠ b → t ≤ min (m a) (m b) ∧ s ≤ max (m a) (m b)

theorem minor_union_strict (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s)
    (hpair : LeastPair m s t) (hsmall : 16*d ≤ s) (hbudget : 258*d*(Fintype.card I)^2 < s)
    (hw : (words X m).Nonempty) :
    ((minorUnion X m d).card:ℝ) < (words X m).card * violation s t d := by
  let P := (univ : Finset I).offDiag
  let A (z : I × I) := observed X m z.1 z.2 (minorFailures (m z.1) (m z.2) d)
  let B := ((words X m).card:ℝ) * violation s t d
  have hp : 0 < B := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hw)) (violation_pos _ _ _)
  have hU : ((minorUnion X m d).card:ℝ) ≤ ∑ z ∈ P, ((A z).card:ℝ) := by
    exact_mod_cast (show (P.biUnion A).card ≤ ∑ z ∈ P, (A z).card from card_biUnion_le)
  have hB : ((P.card:ℝ)*258*d)/s < 1 := by
    have hcard : P.card ≤ (Fintype.card I)^2 := by
      unfold P
      rw [offDiag_card,card_univ,sq]
      exact Nat.sub_le _ _
    rw [div_lt_one (Nat.cast_pos.mpr (by omega : 0 < s))]
    have h' : P.card*258*d < s := by
      rw [mul_assoc,mul_comm P.card]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcard) hbudget
    exact_mod_cast h'
  calc
    _ ≤ _ := hU
    _ ≤ ∑ _z ∈ P, (258*d/(s:ℝ))*B := by
      refine sum_le_sum fun z hz ↦ ?_
      have hab := (mem_offDiag.mp hz).2.2
      obtain ⟨hl,hu⟩ := hpair z.1 z.2 hab
      unfold A
      rw [observed_weight X hab (minor_subset _ _ _)]
      refine (mul_le_mul_of_nonneg_left (minor_ratio hd ht hs hl hu hsmall)
        (Nat.cast_nonneg _)).trans_eq ?_
      unfold B
      ring
    _ = ((P.card:ℝ)*258*d/s)*B := by rw [sum_const,nsmul_eq_mul]; ring
    _ < B := mul_lt_of_lt_one_left hp hB

theorem budget_eventual {s d N : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hN : ∀ᶠ j in atTop, 0 < N j)
    (hs : Tendsto (fun j ↦ (s j:ℝ)/(N j:ℝ)) atTop (𝓝 c))
    (hd : Tendsto (fun j ↦ (d j:ℝ)/(N j:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 16*d j ≤ s j ∧ 258*d j*k^2 < s j := by
  let L := 16+258*k^2
  have h := hd.const_mul (L:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt hs hc,hN] with j hj hj'
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hj')] at hj
  have ht : L*d j < s j := by exact_mod_cast hj
  unfold L at ht
  rw [add_mul,mul_right_comm 258] at ht
  omega

#print axioms minor_ratio
#print axioms minor_union_strict
#print axioms budget_eventual
end
end KiwiLean.P6b.Exact
