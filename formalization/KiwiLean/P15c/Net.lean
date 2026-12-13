import KiwiLean.P15c.BlocksMarked
import KiwiLean.P15c.MixedBlock
import KiwiLean.P15c.Truncate
import KiwiLean.P15c.Sign
import KiwiLean.P15c.Good
import KiwiLean.P15c.Empty
import KiwiLean.P15c.Scaling

/-! Discrepancy on the digit grid. All constants are uniform in the
generating matrices, the digit bijections and the quality parameter. -/
namespace KiwiLean.P15c
open Finset
noncomputable section

private def cost (s : ℕ) := 100*s^2*(16*s*(s+1))
private def factor (s : ℕ) : ℝ := (32*s:ℝ)^(s-1)*32*8^s*2^s
def netConst (s : ℕ) : ℝ := 1 + 2*(1+factor s)*(2*(cost s:ℝ)*(16*s:ℕ))^(s-1)
def jointConst (s q : ℕ) : ℝ := netConst s + (q:ℝ)*2^s + 2
def logConst (s q : ℕ) : ℝ := 1 + (2*s:ℝ)^(2*(s-1))*jointConst s q

theorem netConst_pos (s : ℕ) : 0 < netConst s := by unfold netConst factor; positivity
theorem logConst_pos (s q : ℕ) : 0 < logConst s q := by
  have := netConst_pos s
  unfold logConst jointConst
  positivity
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
    {s m q t : ℕ} [NeZero q] {D : ℝ} {c : Fin s → ℕ → Module.Dual F V}
    {σ : (Fin s × ℕ) → F ≃ Fin q}
theorem net_bounded (hs : 3 ≤ s) (hq : 2 ≤ q) (hf : Fintype.card F = q)
    (hv : Fintype.card V = q^m) (hp : PrefixIndependent F c m t)
    (star : StarBound (digitalPoint m c σ) ((q:ℝ)^m) D) :
    ((m:ℝ)/((t:ℝ)+1)^2)^(s-1) ≤ netConst s * D := by
  have hD := star.half (by omega) (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
  have hd : 0 ≤ D := by linarith
  have hsp : 0 < s := by omega
  have hfac : 0 ≤ factor s := by unfold factor; positivity
  refine le_trans (rescale hs hD (cost s) (16*s) (by unfold cost; exact Nat.succ_le_of_lt (by positivity))
    (by omega) (1+factor s) (by linarith) ?_)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd)
  intro L hL hsize
  let K := 16*s*(s+1)*(t+1)
  have hk : 0 < K := by unfold K; positivity
  have ht : t ≤ K := (Nat.le_succ t).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*s*(s+1)))
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hm : L ≤ m / (100*s^2*K) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    unfold K
    unfold cost at hsize
    convert hsize using 1
    ring
  obtain ⟨start,M,hstart,hcenter,hmark,hu,hdis⟩ :=
    exists_marked_blocks hp hs hk hl (admissible_block_length hs ht hm hl)
  obtain ⟨J,hG,hJ,ha,hcount⟩ := exists_good hs (Nat.succ_pos t) (le_refl K) hL hcenter hmark
  have box (x : V) : |boxError (digitalPoint m c σ) ((q:ℝ)^m)
      (fun j => digitalPoint (start j-1) c σ x j)
      (fun j => digitalPoint (start j+L-1) c σ x j)| ≤ 2^s*D :=
    star.box (fun _ => trunc_nonneg ..) (fun _ => (trunc_lt_one ..).le)
      (fun _ => trunc_mono _ (by omega))
  have hz := mixed_bound c σ start M _ hstart hu hdis (unmarked_lift start M) box
  have hb := fourier_card (show 2 ≤ s by omega) (Nat.succ_pos t) (by positivity) hG hJ
    hz (m+1) (fun a hmem he => firstError_sign hp hf hv hq rfl
      (fun j => ha j _ (Fintype.mem_piFinset.mp hmem j)) he)
  have hc : (L:ℝ)^(s-1) ≤ (32*s:ℝ)^(s-1) * (32*(8^s*(2^s*D))*((t+1:ℕ):ℝ)^(s-1)) :=
    le_trans (by exact_mod_cast hcount) (mul_le_mul_of_nonneg_left hb (by positivity))
  push_cast at hc
  unfold factor
  linarith only [hc, mul_nonneg hd (pow_nonneg (by positivity : 0 ≤ (t:ℝ)+1) (s-1))]

/-- The quality parameter is the least loss at which every short prefix
family is independent. -/
def Quality (F : Type) [Field F] {E : Type} [AddCommGroup E] [Module F E]
    (c : Fin s → ℕ → E) (m t : ℕ) : Prop :=
  t ≤ m ∧ PrefixIndependent F c m t ∧ ∀ u < t, ¬ PrefixIndependent F c m u

theorem exists_quality (F : Type) [Field F] {E : Type} [AddCommGroup E] [Module F E]
    (c : Fin s → ℕ → E) (m : ℕ) : ∃ t, Quality F c m t := by
  classical
  have trivialQ : PrefixIndependent F c m m := by
    intro a ha
    have hz (j : Fin s) : a j = 0 := by
      have hh := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    let : IsEmpty ((j : Fin s) × Fin (a j)) :=
      ⟨fun p => by have := p.2.isLt; have := hz p.1; omega⟩
    exact linearIndependent_empty_type
  have ex : ∃ t, PrefixIndependent F c m t := ⟨m,trivialQ⟩
  exact ⟨Nat.find ex, Nat.find_min' ex trivialQ, Nat.find_spec ex,
    fun _ hu => Nat.find_min ex hu⟩

theorem net_joint (hs : 3 ≤ s) (hq : 2 ≤ q) (hf : Fintype.card F = q)
    (hv : Fintype.card V = q^m) (ht : Quality F c m t)
    (star : StarBound (digitalPoint m c σ) ((q:ℝ)^m) D) :
    max ((q:ℝ)^t) (((m:ℝ)/((t:ℝ)+1)^2)^(s-1)) ≤ jointConst s q * D := by
  have hD := star.half (by omega) (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
  have hd : 0 ≤ D := by linarith
  have hc := netConst_pos s
  unfold jointConst
  refine max_le ?_ ((net_bounded hs hq hf hv ht.2.1 star).trans
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (q:ℝ)*2^s by positivity]) hd))
  by_cases hz : t = 0
  · rw [hz,pow_zero]
    linarith only [hD, mul_nonneg hc.le hd, show 0 ≤ (q:ℝ)*2^s*D by positivity]
  have low := empty_prefix_bound hq ht.1 (ht.2.2 (t-1) (by omega)) star
  have he : (q:ℝ)^t = (q:ℝ)^(t-1)*q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) q),
    mul_nonneg hc.le hd,hd]

theorem net_general (hs : 3 ≤ s) (hq : 2 ≤ q) (hf : Fintype.card F = q)
    (hv : Fintype.card V = q^m) (hm : 1 ≤ m)
    (star : StarBound (digitalPoint m c σ) ((q:ℝ)^m) D) :
    ((m:ℝ)/(1+Real.log m)^2)^(s-1) ≤ logConst s q * D := by
  obtain ⟨t,ht⟩ := exists_quality F c m
  have hD := star.half (by omega) (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
  have hd : 0 ≤ D := by linarith
  obtain ⟨h1,h2⟩ := max_le_iff.mp (net_joint hs hq hf hv ht star)
  exact (uniform_log hs hq hm hd h1 h2).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd)

#print axioms net_joint
#print axioms net_general
end
end KiwiLean.P15c
