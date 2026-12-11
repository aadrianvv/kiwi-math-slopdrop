import KiwiLean.PermutationCompression.Wave42_6Upper

namespace KiwiLean.Wave42_6
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def overlapMu (s : Finset α) : ℝ := (s.card : ℝ)^2/Fintype.card α

theorem overlap_mean (s : Finset α) : permMean (fun σ => ((overlap s σ).card:ℝ))=overlapMu s := by
  simpa [permMean,overlapMu,Nat.descFactorial_one] using overlap_falling_moment 1 s

theorem permMean_sub (f g : Equiv.Perm α → ℝ) :
    permMean (fun p => f p-g p)=permMean f-permMean g := by
  unfold permMean
  rw [Finset.sum_sub_distrib,sub_div]

theorem permMean_const (c : ℝ) : permMean (fun _ : Equiv.Perm α => c)=c := by
  have H : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  unfold permMean
  simp [mul_comm _ c,H]

theorem overlap_variance_le (s : Finset α) (hd : 2≤Fintype.card α) :
    permMean (fun σ => (((overlap s σ).card:ℝ)-overlapMu s)^2) ≤ overlapMu s := by
  let d : ℝ := Fintype.card α
  let q : ℝ := s.card
  let μ := overlapMu s
  have hdR : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hd1 : 0<d-1 := by linarith
  have hqd : q≤d := by dsimp [q,d]; exact_mod_cast Finset.card_le_univ s
  have H2 : permMean (fun σ => ((overlap s σ).card:ℝ)*(((overlap s σ).card:ℝ)-1)) =
      (q*(q-1))^2/(d*(d-1)) := by
    simpa only [permMean,q,d,Nat.cast_descFactorial_two] using overlap_falling_moment 2 s
  have Hlit (σ : Equiv.Perm α) :
      (((overlap s σ).card:ℝ)-μ)^2 =
       ((overlap s σ).card:ℝ)*(((overlap s σ).card:ℝ)-1) +
        (1-2*μ)*((overlap s σ).card:ℝ) + μ^2 := by ring
  change permMean (fun σ => (((overlap s σ).card:ℝ)-μ)^2)≤μ
  simp_rw [Hlit]
  rw [permMean_add,permMean_add,permMean_const_mul,H2,overlap_mean,permMean_const]
  change (q*(q-1))^2/(d*(d-1)) + (1-2*μ)*μ + μ^2 ≤ μ
  suffices H : (q*(q-1))^2/(d*(d-1)) ≤ μ^2 by linarith
  by_cases hs : s.card=0
  · have hq : q=0 := by simp [q,hs]
    simp [μ,overlapMu,hq,hs]
  · have hq1 : 1≤q := by dsimp[q]; exact_mod_cast (show 1≤s.card by omega)
    have hq0 : 0≤q := by linarith
    have Hratio : (q-1)/q ≤ (d-1)/d := (div_le_div_iff₀ (by linarith) hd0).mpr (by nlinarith)
    have Hrat2 := sq_le_sq' (show -((d-1)/d)≤(q-1)/q by linarith [show 0≤(d-1)/d by positivity, show 0≤(q-1)/q by positivity]) Hratio
    have HD : ((d-1)/d)^2 ≤ (d-1)/d := by
      have H : 0≤(d-1)/d := by positivity
      have J : (d-1)/d ≤ 1 := (div_le_one hd0).mpr (by linarith)
      nlinarith
    have K := Hrat2.trans HD
    rw [div_pow] at K
    have L := (div_le_div_iff₀ (show 0<q^2 by positivity) hd0).mp K
    change (q*(q-1))^2/(d*(d-1)) ≤ (q^2/d)^2
    rw [div_pow,mul_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = (q^2*d)*((q-1)^2*d) := by ring
      _ ≤ (q^2*d)*((d-1)*q^2) := mul_le_mul_of_nonneg_left L (by positivity)
      _ = _ := by ring

noncomputable def smallOverlapProb (s : Finset α) : ℝ :=
  permMean (fun σ => if (overlap s σ).card < 2 then 1 else 0)

theorem smallOverlapProb_le (s : Finset α) (hd : 2≤Fintype.card α) (hμ : 2≤overlapMu s) :
    smallOverlapProb s≤4/overlapMu s := by
  let μ := overlapMu s
  have Hμ : 2≤μ := hμ
  have H (σ : Equiv.Perm α) :
      (μ-1)^2*(if (overlap s σ).card<2 then (1:ℝ) else 0) ≤ (((overlap s σ).card:ℝ)-μ)^2 := by
    split_ifs with hc
    · have hC : ((overlap s σ).card:ℝ)≤1 := by exact_mod_cast (show (overlap s σ).card≤1 by omega)
      have HK := sq_le_sq' (show -(μ-((overlap s σ).card:ℝ))≤μ-1 by linarith)
        (show μ-1≤μ-((overlap s σ).card:ℝ) by linarith)
      simpa only [mul_one,sub_sq_comm] using HK
    · simpa using sq_nonneg (((overlap s σ).card:ℝ)-μ)
  have Z := (permMean_mono H).trans (overlap_variance_le s hd)
  rw [permMean_const_mul] at Z
  change (μ-1)^2*smallOverlapProb s≤μ at Z
  have hP : 0≤smallOverlapProb s := permMean_nonneg _ (by intro σ; split_ifs <;> norm_num)
  have HM : μ^2/4≤(μ-1)^2 := by nlinarith
  have HH := (mul_le_mul_of_nonneg_right HM hP).trans Z
  change smallOverlapProb s≤4/μ
  apply (le_div_iff₀ (by linarith : 0<μ)).mpr
  by_contra! h
  have HC := mul_lt_mul_of_pos_right h (show 0<μ by linarith)
  nlinarith

#print axioms smallOverlapProb_le
end KiwiLean.Wave42_6
