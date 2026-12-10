module

public import KiwiLean.Wave5_6GenericIdentity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators NNReal
open KiwiLean.Wave5_6 KiwiLean.Wave5_6.General
namespace KiwiLean.Wave5_6

noncomputable def positiveClusterCoeff {m : ℕ} (σ : Perm m) (n : ℕ) : ℝ≥0 :=
  if 1<n then (Fintype.card (PrefixWord (σ:=σ) n):ℝ≥0) / n.factorial else 0

theorem prefix_length_mod {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    {n : ℕ} (hn : 1<n) (x : PrefixWord (σ:=σ) n) :
    n = m + d*((n-m)/d) := by
  rcases x.property with ⟨rfl,_⟩ | ⟨t,he,hn',hc⟩
  · omega
  have hp (j : ℕ) (hj : j ∈ 0::t) : hasGeneralPattern (σ:=σ) (permSeq x.val.1) j :=
    (starts_bounded (σ:=σ) x.val.2.property j (he.symm ▸ hj)).2
  have hst : (0::t).Pairwise (· < ·) := he ▸ startsOf_strict x.val.2.val
  obtain ⟨D,hD,_⟩ := general_overlap_length_parity (σ:=σ) d rule _ 0 t hst (by simpa using hc) hp
  simp only [zero_add] at hD
  rw [hn'] at hD
  rw [hD,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]

/-- At every cluster degree the root-of-minus-one rotation removes
the alternating sign; this includes the sparse gap-class families. -/
theorem rotated_cluster_coefficient {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (ζ : ℂ) (hζ : ζ^d = -1) (n : ℕ) (hn : 1<n) :
    ζ^n * (PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹):ℝ) =
      ζ^m * (positiveClusterCoeff σ n:ℝ) := by
  classical
  have HS : prefixWeight (σ:=σ) n =
      (Fintype.card (PrefixWord (σ:=σ) n):ℤ)*(-1)^((n-m)/d+1) := by
    unfold prefixWeight
    simp_rw [prefix_sign_of_gap_class (σ:=σ) d hd rule hn]
    simp
  have Hcoef : PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹) =
      -((Fintype.card (PrefixWord (σ:=σ) n):ℝ)*(-1)^((n-m)/d+1)/(n.factorial:ℝ)) := by
    rw [avoid_inverse_eq,map_sub,PowerSeries.coeff_one,ite_eq_right (by omega : n≠0),
      zero_sub,prefixEGF,PowerSeries.coeff_mk,prefixCoeff,ite_eq_right (by omega : n≠0),HS]
    push_cast
    rfl
  rw [Hcoef,positiveClusterCoeff,ite_eq_left hn]
  push_cast
  by_cases h : Nonempty (PrefixWord (σ:=σ) n)
  · obtain ⟨x⟩ := h
    let D := (n-m)/d
    have Hn := prefix_length_mod σ d hd rule hn x
    have Hr : ζ^n = ζ^m*(-1)^D := by
      conv_lhs => rw [Hn,pow_add,pow_mul,hζ]
    rw [Hr]
    change ζ^m*(-1:ℂ)^D * -((Fintype.card (PrefixWord (σ:=σ) n):ℂ)*(-1)^((n-m)/d+1)/n.factorial) = _
    have Hsquare : ((-1:ℂ)^D)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    change ζ^m*(-1:ℂ)^D * -((Fintype.card (PrefixWord (σ:=σ) n):ℂ)*(-1)^(D+1)/n.factorial) = _
    rw [pow_succ]
    linear_combination (-ζ^m*(Fintype.card (PrefixWord (σ:=σ) n):ℂ)/n.factorial*(-1:ℂ))*Hsquare
  · have : IsEmpty (PrefixWord (σ:=σ) n) := not_nonempty_iff.mp h
    simp

#print axioms rotated_cluster_coefficient
end KiwiLean.Wave5_6
