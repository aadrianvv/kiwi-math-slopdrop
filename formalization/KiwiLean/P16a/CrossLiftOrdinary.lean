module

public import KiwiLean.P16a.CrossLiftBasic

/-! Ordinary graph growth and the small-support alternative. -/
@[expose] public section
namespace KiwiLean.P16a.CrossLift
open Finset Bicycle Real
open scoped Nat.Prime

variable {n t X M : ℕ} {D : ℝ} {a b : ℕ → ℕ} {A : Finset ℕ}

private lemma radius {S v u : ℕ} (ht : 10^7 ≤ t) (hu : u = t/4)
    (hv : v ≤ 2*S+2*u) :
    1+(v:ℝ)/u ≤ 20*(1+(S:ℝ)/t) := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : (t:ℝ) ≤ 5*u := by exact_mod_cast (show t ≤ 5*u by omega)
  have hb : (v:ℝ) ≤ 2*S+2*u := by exact_mod_cast hv
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) S),
    mul_le_mul_of_nonneg_right hb ht'.le, mul_pos ht' hu',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) S) hu'.le]

lemma ordinary (H : MiddleGraph A n X a b)
    (hv : (vertices a b A).card ≤ 2*π n.sqrt + 2*(t/4))
    (hg : (vertices a b A).card + t/4 ≤ A.card)
    (ho : ∀ i ∈ A, a i ≠ b i)
    (ht : 10^7 ≤ t) (hx : π (n/X^2) ≤ M/4)
    (hm : 0 < M) (hu : 4*M ≤ t/4) (hd : 0 ≤ D)
    (hl : log (2+(t:ℝ)/M) ≤ 10*D) :
    ∃ F ⊆ A, (F.biUnion Nat.primeFactors).card + M/2 ≤ F.card ∧
      (F.card:ℝ) ≤ 10^12*(1+(π n.sqrt:ℝ)/t)*M*D := by
  obtain ⟨F,hF,hg',hs⟩ := forest_excess a b A hm hu le_rfl hg
  refine ⟨F,hF,?_,hs.trans ?_⟩
  · have he : terminalSupport X a b F = ∅ := by
      have hh : (F.filter fun i => a i = b i) = ∅ :=
        filter_eq_empty_iff.mpr fun i hi => ho i (hF hi)
      simp [terminalSupport,hh]
    have := support_bound H hF
    rw [he,card_empty] at this
    omega
  · have hr := radius ht rfl hv
    have hl' : log (2+((t/4:ℕ):ℝ)/M) ≤ 10*D :=
      (log_le_log (by positivity) (add_le_add_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ 4))
          (Nat.cast_nonneg _)) _)).trans hl
    have hpos : 0 ≤ log (2+((t/4:ℕ):ℝ)/M) := log_nonneg
      (by linarith only [show 0 ≤ ((t/4:ℕ):ℝ)/M by positivity])
    have he := mul_le_mul
      (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1000*(M:ℝ))) hl' hpos (by positivity)
    linarith only [he, show 0 ≤ (1+(π n.sqrt:ℝ)/t)*M*D by positivity]

lemma small (hA : A ⊆ Icc 1 n) (ha : A.card = π n+t)
    (h₀ : CrossThin t X M D (fun P => (∏ p ∈ P, p) ≤ n))
    (hx : n.sqrt ≤ X) :
    ∃ F ⊆ A, (F.biUnion Nat.primeFactors).card + M ≤ F.card ∧
      (F.card:ℝ) ≤ 2*(10^9*M*D) := by
  obtain ⟨E,H⟩ := exists_pairs hA
  obtain ⟨T,ht,hg,hs⟩ := h₀.apply E (pairSupport n)
    (by have := H.count_excess hA ha; omega)
    (fun B _ => (pairSupport_subset n B).trans (Nat.primesLE_mono hx)) H.prod
  obtain ⟨F,hF,hsize,hgain⟩ := H.lift ht
  have hsize' : (F.card:ℝ) ≤ 2*T.card := by exact_mod_cast hsize
  exact ⟨F,hF,by omega,hsize'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))⟩

end KiwiLean.P16a.CrossLift
