import KiwiLean.R411.IntegerWindows
import KiwiLean.R411.RationalJets

/-! # The common scale in the integer recurrence -/
namespace KiwiLean.R411.RationalJets
variable {n m k : ℕ}

theorem packet_normalization (hm : m ≤ n) :
    ∃ w : ℚ, 0 < w ∧ ∀ a : ℕ,
    let v := packet n a m
    let z := values n (a/1000) m
    (v.1:ℚ) = w*z.1 ∧ (v.2.1:ℚ) = w*z.2.1 ∧ (v.2.2:ℚ) = w*z.2.2 := by
  induction m with
  | zero =>
    refine ⟨(2^(n-1)*(n.factorial:ℚ))⁻¹,by positivity,?_⟩
    intro a
    simp [packet,values]
    field_simp
  | succ m ih =>
    obtain ⟨w,hw,h⟩ := ih (by omega)
    let k := n-(m+1)
    have hkn : k < n := by unfold k; omega
    have hp : (k:ℚ)^2 < (n:ℚ)^2 := by gcongr
    have hd := sub_pos.mpr hp
    refine ⟨1000000*((n:ℚ)^2-k^2)*w,by positivity,?_⟩
    intro a
    obtain ⟨h1,h2,h3⟩ := h a
    rw [packet,values]
    dsimp only
    rw [show n-(m+1)=k by rfl]
    have hh : k^2 ≤ n^2 := by gcongr
    push_cast [Nat.cast_sub hh]
    rw [h1,h2]
    refine ⟨?_,by ring,by ring⟩
    field_simp
    ring

theorem values_one (hn : 0 < n) (hk : k ≤ n) :
    (values n 1 (n-k)).1 = d n k := by
  apply Rat.cast_injective (α := ℝ)
  rw [d_cast, (values_cast hn (Nat.add_sub_of_le hk) 1).1,Rat.cast_one,Spline.D_eval hn hk]

theorem d_pos (hn : 0 < n) (k : ℕ) : 0 < d n k := by unfold d; positivity

theorem d_prev (hn : 2 ≤ n) (hk : k < n) :
    d (n-1) k/d n k = ((n:ℚ)-1)*(n-k)/(n*(n-1+k)) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [d_cast,d_cast,prev_ratio hn hk]

#print axioms packet_normalization
end KiwiLean.R411.RationalJets
