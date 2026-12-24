import KiwiLean.P4b.QuarterContacts
import Mathlib.Tactic.Positivity

/-! Any maximizer lands in a central unit window. Comparing first with
the two boundaries of a buffered window and then with exterior points
gives independent one-sided area tests beyond those boundaries. -/
namespace KiwiLean.P4b.Quarter
open Real Set
noncomputable section

variable {N k : ℕ} {B I : ℝ → ℝ} {M t w : ℝ}

/-- The concave support of slope w touches I at t. -/
def contact (I : ℝ → ℝ) (N : ℕ) (t w : ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) (6*N), I y-w*y ≤ I t-w*t

theorem central_contact (hN : 2 ≤ N) (hc : central B I N)
    (hw : w ∈ Icc (B (3*N)-√N) (B (3*N)+√N)) (ht : t ∈ Icc (0:ℝ) (6*N))
    (h : contact I N t w) : 2*(N:ℝ) < t ∧ t < 4*N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < √N := by positivity
  have hj := h (3*N) ⟨by linarith, by linarith⟩
  constructor
  · by_contra! h'
    have hb := hc.1 (3*N-t) ⟨by linarith, by linarith [ht.1]⟩
    unfold back at hb
    rw [sub_sub_cancel] at hb
    have hu := mul_lt_mul_of_pos_right (show w < B (3*N)+2*√N by linarith [hw.2])
      (show 0 < 3*(N:ℝ)-t by linarith)
    linarith only [hu,hj,hb]
  by_contra! h'
  have hb := hc.2 (t-3*N) ⟨by linarith, by linarith [ht.2]⟩
  unfold forth at hb
  rw [show 3*(N:ℝ)+(t-3*N) = t by ring] at hb
  have hu := mul_lt_mul_of_pos_right (show B (3*N)-2*√N < w by linarith [hw.1])
    (show 0 < t-3*(N:ℝ) by linarith)
  linarith only [hu,hj,hb]

theorem contact_test (hN : 2 ≤ N) (hk : k ∈ sites N) (hM : 0 ≤ M)
    (ht : t ∈ Icc (k:ℝ) (k+1)) (h : contact I N t w)
    (hm : localOK B I (k-1) M) :
    w ∈ Icc (B (k-1)-M) (B (k-1)+M) ∧ outer B I N M k := by
  let a := (k:ℝ)-1
  let d := a+3
  have ed : (k:ℝ)+2 = d := by unfold d a; ring
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hli,hri⟩ := mem_sites hk
  have h₁ : a+1 ≤ t := by unfold a; linarith [ht.1]
  have h₂ : t+1 ≤ d := by linarith [ht.2]
  have h₃ : (N:ℝ) ≤ a := by unfold a; linarith
  have h₄ : d+N ≤ 6*(N:ℝ) := by linarith
  have hta : t ∈ Icc a d := ⟨by linarith,by linarith⟩
  have hA := (abs_le.mp (hm.2 t hta a ⟨le_rfl,by unfold a; linarith⟩)).2
  have hD := (abs_le.mp (hm.2 t hta d ⟨by unfold d; linarith,le_rfl⟩)).2
  change I t - I a - (t-a)*B a ≤ M at hA
  change I t - I d - (t-d)*B a ≤ M at hD
  have hlo : B a-M ≤ w := by
    by_contra! hv
    have hc := h d ⟨by linarith [hta.1,hta.2],by linarith⟩
    have hp := mul_lt_mul_of_pos_right hv (show 0 < d-t by linarith)
    linarith only [hD,hc,hp,mul_le_mul_of_nonneg_right h₂ hM]
  have hhi : w ≤ B a+M := by
    by_contra! hv
    have hc := h a ⟨by linarith,by linarith [hta.1,hta.2]⟩
    have hp := mul_lt_mul_of_pos_right hv (show 0 < t-a by linarith)
    linarith only [hA,hc,hp,mul_le_mul_of_nonneg_right h₁ hM]
  refine ⟨⟨hlo,hhi⟩,?_,?_⟩
  · intro s hs
    have hc := h (a-s) ⟨by linarith [hs.2],by linarith [hs.1,hta.1,hta.2]⟩
    have hp := mul_le_mul_of_nonneg_right hlo (show 0 ≤ t-a+s by linarith [hs.1])
    change I (a-s) - I a + s*B a ≤ 4*M*(1+s)
    linarith only [hA,hc,hp,mul_le_mul_of_nonneg_right (show t-a ≤ 3 by unfold d at h₂; linarith) hM,
      mul_nonneg hM hs.1]
  intro s hs
  rw [ed]
  have hc := h (d+s) ⟨by linarith [hs.1,hta.1,hta.2],by linarith [hs.2]⟩
  have hp := mul_le_mul_of_nonneg_right hhi (show 0 ≤ d-t+s by linarith [hs.1])
  have hd : -M ≤ B d-B a := (abs_le.mp hm.1).1
  change I (d+s) - I d - s*B d ≤ 4*M*(1+s)
  linarith only [hD,hc,hp,mul_le_mul_of_nonneg_right hd hs.1,
    mul_le_mul_of_nonneg_right (show d-t ≤ 3 by unfold d; linarith) hM,mul_nonneg hM hs.1]

#print axioms central_contact
#print axioms contact_test
end
end KiwiLean.P4b.Quarter
