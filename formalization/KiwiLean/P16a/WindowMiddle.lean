module

public import KiwiLean.P16a.WindowSplit
public import KiwiLean.P16a.WindowThin

/-! A logarithmic error bound for the middle range. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real
open scoped Nat.Prime

theorem Window.middle {n t : ℕ} {θ d : ℝ} {A : Finset ℕ}
    (h : Window n d) (hθ : 1/3+1000*d ≤ θ) (hz : θ ≤ 1/2)
    (ht : (n:ℝ)^θ ≤ t) (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) :
    ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^((1:ℝ)/20)⌋₊ < X.card ∧
      X.card ≤ ⌊(n:ℝ)^(B θ+120*d)⌋₊ := by
  let x := θ-4*d
  let U := ⌊(n:ℝ)^(x-50*d)⌋₊
  let w := 1/2-θ+6*d
  have hd := h.pos
  have hx : x ≤ 1/2 := by unfold x; linarith
  have hη : 0 < 50*d := by positivity
  have hr := h.reservoir hθ hz
  have hc := chain_le_B (show 1/3 ≤ θ by linarith)
  unfold chain at hc
  have hD := D_le_B (show 1/3 ≤ θ by linarith)
  rw [D_eq_three (by linarith)] at hD
  rcases h.split hθ hz ht hA ha with ⟨E,hE,hsize,hsub⟩ | ⟨F,hF,a,b,C,G,H,hC⟩
  · let c := 2/3-x+50*d
    have hc₀ : D x = 2/3-x := D_eq_three (by linarith)
    have hthin := h.direct (ι := ℕ) (show x ≤ 1 by linarith) hη
      (show D x < c by unfold c; linarith)
      (by unfold c x; linarith) (show c+d ≤ B θ+120*d by unfold c x; linarith)
      (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    have hp : ∀ i ∈ E, ∀ p ∈ i.primeFactors, 1 ≤ p ∧ (p:ℝ) ≤ (n:ℝ)^(x-50*d) := by
      intro i hi p hp
      have hh := hsub i hi hp
      exact ⟨(Nat.prime_of_mem_primesLE hh).pos,
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hh)).trans (Nat.floor_le (by positivity))⟩
    obtain ⟨X,hX,hgain,hcard⟩ := hthin E Nat.primeFactors hsize hp fun i hi ↦ by
      obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp (hA (hE hi))
      exact (Nat.le_of_dvd hi₀ i.prod_primeFactors_dvd).trans hi₁
    have hπ (y : ℕ) : π y ≤ y := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_filter_le (Ioc 0 y) Nat.Prime
    have hsep := h.sep_nat (by norm_num : (0:ℝ) ≤ 1/20) (show 1/20+d ≤ c by unfold c; linarith)
    have := hπ ⌊(n:ℝ)^((1:ℝ)/20)⌋₊
    exact ⟨X,hX.trans hE,by omega,Nat.le_floor hcard⟩
  · let z := terminal x + 100*d
    have hthin := h.direct_terminal (ι := Finset ℕ) hx hη
      (show terminal x + 2*(50*d) ≤ z by unfold z; linarith)
      (by unfold z terminal x; linarith) (le_refl (z+d))
      (by unfold z terminal; linarith) (by linarith)
    obtain ⟨hp,hprod,hpair⟩ := G.loop_inputs H h.base (θ := x) (η := 50*d) rfl
    obtain ⟨T,hT,hgain,hsize⟩ := hthin C (loopSupport a b U) hC hp hprod hpair
    obtain ⟨hsub,hcard⟩ := H.total hT
    have hcost := G.lift_collection H hT hgain
    change n/U^2 + _ < ⌊(n:ℝ)^z⌋₊ at hr
    change _ + ⌊(n:ℝ)^z⌋₊ ≤ _ + n/U^2 at hcost
    refine ⟨_,hsub.trans hF,by omega,Nat.le_floor (hcard.trans ?_)⟩
    apply (mul_le_mul_of_nonneg_right hsize (rpow_nonneg (Nat.cast_nonneg n) w)).trans
    rw [← rpow_add h.npos]
    exact rpow_le_rpow_of_exponent_le h.one (by unfold z terminal w x; linarith)

end KiwiLean.P16a
