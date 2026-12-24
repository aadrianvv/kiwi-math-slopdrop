import KiwiLean.P6b.ExactActualNonstar
import KiwiLean.P6b.ExactNonstarWitness

/-! Aggregate the nonstar words by the number of touched positions. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] {k : ℕ} {m : Fin k → ℕ}

def usableNonstar (e : Blocks m ≃ V) : Finset (Interleaving m (Fintype.card V)) :=
  open Classical in
    univ.filter (fun w ↦ ¬ WordIncident w ∧ (assignments e w).Nonempty)

def wordMass (e : Blocks m ≃ V) (w : Interleaving m (Fintype.card V)) : ℝ :=
  ((assignments e w).card:ℝ)/(∏ i, (m i).factorial : ℕ)

theorem nonstar_remainder (k : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C ≥ 0, ∀ {V : Type} [Fintype V] [PartialOrder V] {m : Fin k → ℕ}
      (e : Blocks m ≃ V) (_hs : ∀ x y, e x < e y → x.1 < y.1),
      let n := Fintype.card V
      let d := (omissions e).card
      0 < n → (∀ i, (n:ℝ)/K ≤ (m i-2*d+1 : ℕ)) →
      2*(d:ℝ)*k*K/n ≤ 1/2 →
      ∑ w ∈ usableNonstar e, wordMass e w ≤
        C*((orderedPairs (omissions e)).card:ℝ)/(n:ℝ)^4 := by
  obtain ⟨C,hC,H⟩ := ExactWordInversion.sum_coded_nonstar k
  refine ⟨C*(k*K)^4,by positivity,?_⟩
  intro V _ _ m e hs n d hn hm hsmall
  classical
  let P := usableNonstar e
  let A (r : ℕ) := P.filter (fun w ↦ touchedCount w-4 = r)
  let a := ((orderedPairs (omissions e)).card:ℝ)
  let b := (n:ℝ)/K
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < b := div_pos hn' hK
  have hP (w) (hw : w ∈ P) : ¬WordIncident w ∧ (assignments e w).Nonempty :=
    (mem_filter.mp hw).2
  have hv (w) (hw : w ∈ P) : 4 ≤ touchedCount w ∧ touchedCount w ≤ 2*d :=
    ⟨(nonstar_witness w (hP w hw).1).1,touchedCount_le hs (hP w hw).2⟩
  have hcard (r : ℕ) : (A r).card ≤ ((r+4)+1)^(2*k)*k^(r+4) := by
    apply description_bound (A r)
    intro w hw
    have hh := hv w ((mem_filter.mp hw).1)
    have h₀ := (mem_filter.mp hw).2
    omega
  have hwMass (r : ℕ) (w) (hw : w ∈ A r) :
      wordMass e w ≤ a*(2*(d:ℝ))^r*(K/n)^(r+4) := by
    have hw' := (mem_filter.mp hw).1
    obtain ⟨_,f,h01,h23⟩ := nonstar_witness w (hP w hw').1
    have hpart (i : Fin k) : b ≤ (m i - (touchedPart w i).card + 1 : ℕ) := by
      have hh := (touchedPart_le w i).trans (hv w hw').2
      have h' : m i - 2*d + 1 ≤ m i - (touchedPart w i).card + 1 := by omega
      exact (hm i).trans (by exact_mod_cast h')
    have h := actual_nonstar_mass hs f h01 h23 hb hpart
    simpa only [wordMass,(mem_filter.mp hw).2,b,inv_div,a,d] using h
  have hdecomp : (∑ w ∈ P, wordMass e w) =
      ∑ r ∈ range (2*d+1), ∑ w ∈ A r, wordMass e w := by
    simp only [A,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    have hh : touchedCount w-4 ∈ range (2*d+1) := by
      have hv' := (hv w hw).2
      exact mem_range.mpr (by omega)
    rw [sum_ite_eq,ite_eq_left hh]
  have hmain := H (2*d+1) hn' (show 0 ≤ (d:ℝ) by positivity)
    (show 0 ≤ a/8 by unfold a; positivity) hK.le hsmall
  rw [hdecomp]
  calc
    _ ≤ ∑ r ∈ range (2*d+1), (Nat.card (ExactWordInversion.Description k (r+4)):ℝ) *
        ((r:ℝ)+4)^4 * (8*(a/8)) * (2*(d:ℝ))^r * (K/n)^(r+4) := by
      apply sum_le_sum
      intro r _
      have hF : 0 ≤ a*(2*(d:ℝ))^r*(K/n)^(r+4) := by unfold a; positivity
      have hA : ((A r).card:ℝ) ≤ (Nat.card (ExactWordInversion.Description k (r+4)):ℝ) := by
        rw [ExactWordInversion.description_card]
        exact_mod_cast hcard r
      calc
        _ ≤ ((A r).card:ℝ)*(a*(2*(d:ℝ))^r*(K/n)^(r+4)) := by
          simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (hwMass r)
        _ ≤ (Nat.card (ExactWordInversion.Description k (r+4)):ℝ)*
            (a*(2*(d:ℝ))^r*(K/n)^(r+4)) := mul_le_mul_of_nonneg_right hA hF
        _ ≤ _ := by
          rw [show 8*(a/8) = a by ring]
          have hp : (1:ℝ) ≤ ((r:ℝ)+4)^4 := by
            exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          conv_lhs => rw [show (Nat.card (ExactWordInversion.Description k (r+4)):ℝ) *
            (a*(2*(d:ℝ))^r*(K/n)^(r+4)) =
            (Nat.card (ExactWordInversion.Description k (r+4)):ℝ)*1*a*(2*(d:ℝ))^r*(K/n)^(r+4) by ring]
          gcongr
    _ ≤ C*(8*(k*K)^4)*(a/8)/(n:ℝ)^4 := hmain
    _ = _ := by ring

#print axioms nonstar_remainder

end
end KiwiLean.P6b.Exact
