import KiwiLean.P6b.ExactWordTail

/-! The finite code for a touched subword consists of the two end lengths
for each color and the color at each touched position. The probability
estimate amortizes the choice of four disjoint-edge endpoints. -/
namespace KiwiLean.P6b.ExactWordInversion

open Finset
noncomputable section

def Description (k v : ℕ) :=
  (Fin k → Fin (v+1) × Fin (v+1)) × (Fin v → Fin k)

theorem description_card (k v : ℕ) :
    Nat.card (Description k v) = (v+1)^(2*k)*k^v := by
  unfold Description
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_prod]
  simp only [Nat.card_fin]
  rw [← pow_two,← pow_mul]

/-- After evaluating the code count, the nonstar tail has the requisite
uniform constant. The number of layers is held fixed as n grows. -/
theorem sum_coded_nonstar (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℕ) {n d M K : ℝ}, 0 < n → 0 ≤ d → 0 ≤ M → 0 ≤ K →
      2*d*k*K/n ≤ 1/2 →
      ∑ w ∈ range T, (Nat.card (Description k (w+4)):ℝ) *
        ((w:ℝ)+4)^4 * (8*M) * (2*d)^w * (K/n)^(w+4) ≤
        C * (8*(k*K)^4) * M / n^4 := by
  obtain ⟨C,hC,H⟩ := nonstar_mass_upper k
  refine ⟨C,hC,?_⟩
  intro T n d M K hn hd hM hK hsmall
  let a := 8*M*(k*K/n)^4
  let z := 2*d*k*K/n
  have ha : 0 ≤ a := by unfold a; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ ≤ ∑ w ∈ range T, ((w:ℝ)+5)^(2*k+4)*a*z^w := by
      apply sum_le_sum
      intro w _
      rw [description_card]
      push_cast
      have hh : ((w:ℝ)+4)^4 ≤ ((w:ℝ)+5)^4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc
        _ ≤ ((w:ℝ)+4+1)^(2*k) * (k:ℝ)^(w+4) *
            ((w:ℝ)+5)^4 * (8*M) * (2*d)^w * (K/n)^(w+4) := by
          gcongr
        _ = _ := by
          unfold a z
          rw [pow_add (_ : ℝ) (2*k) 4]
          have he : (w:ℝ)+4+1 = w+5 := by ring
          rw [he, pow_add (k:ℝ) w 4, pow_add (K/n) w 4]
          rw [show (k:ℝ)*K/n = k*(K/n) by ring]
          rw [show 2*d*k*K/n = (k*(K/n))*(2*d) by ring,mul_pow,mul_pow,mul_pow]
          ring
    _ ≤ C*a := H T ha hz hsmall
    _ = _ := by unfold a; ring

#print axioms description_card
#print axioms sum_coded_nonstar

end
end KiwiLean.P6b.ExactWordInversion
