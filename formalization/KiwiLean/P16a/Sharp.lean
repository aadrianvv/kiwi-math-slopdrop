module
public import KiwiLean.P16a.SharpList
public import KiwiLean.P16a.SharpPath
public import KiwiLean.P16a.SharpPermutation
public import KiwiLean.P16a.SharpScale
public import KiwiLean.P16a.SharpPair
public import KiwiLean.P16a.SharpTheta

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Finset
open scoped Nat.Prime

theorem sharp_of_theta (hθ : ∀ A : ℕ, ∀ᶠ X : ℝ in atTop, |Chebyshev.theta X - X| ≤ X/(log X)^A)
    {A : ℕ} {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/(log n)^(A+1))) :
    (fun n => (f (π n+t n) n:ℝ) - 2*π n.sqrt) =o[atTop]
      (fun n : ℕ => (π n.sqrt:ℝ)/(log n)^A) := by
  apply sharp_error_of ht ho
  filter_upwards [ht,sharp_parameters ht ho,sharp_pair hθ (A+1),sharp_list (A+1)]
    with n ht' hp hpair hlist W N S l hl
  obtain ⟨hc,hw,htn,hcount⟩ := hp
  change W^3 ≤ n at hc
  change W*100 ≤ n.sqrt at hw
  change 1024*t n ≤ N at htn
  change N + 2*(N+t n) ≤ π W at hcount
  have hn : (W:ℝ)*100 ≤ √(n:ℝ) := by
    refine le_trans (b := (n.sqrt:ℝ)) (by exact_mod_cast hw) ?_
    rw [← nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (by positivity)
  obtain ⟨q,hq,hp',he,had⟩ := hlist hpair W ((N+t n)*l) hn hl
  obtain ⟨P,hP,hN⟩ := exists_subset_card_eq
    (show N ≤ (Nat.primesLE W).card by rw [Nat.primesLE_card_eq_primeCounting]; omega)
  obtain ⟨rows,ha,hr,hs⟩ := exists_sharp_rows hN ht' htn
    (by omega : N-64*t n+64*t n ≤ N)
  have hww : W*W ≤ n := by
    have := Nat.sqrt_le n
    exact (Nat.mul_le_mul (by omega : W ≤ n.sqrt) (by omega : W ≤ n.sqrt)).trans this
  obtain ⟨b,hb,hb',hw',had'⟩ := sharp_path (m := N+t n) (l := l) hP
    (by rw [hN]; exact hcount) hww hq hp' he had
  exact chain_lower_adjacent ht' (by rw [hN]) hP ha hr hs hb hb' hw' had'
    (by rwa [← pow_succ])

end KiwiLean.P16a
