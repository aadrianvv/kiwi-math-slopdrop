import KiwiLean.S0003.PairBudget
import KiwiLean.S0003.WindowBounds

/-! Derive the entire lower-tail mesh condition from a local raw
two-site estimate, a relative bound for the distant pairs and a lower
bound on the vacancy mean. No variance estimate is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real MeasureTheory

variable {α Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → ℝ → M} {d : ℕ} {a r A t δ : ℝ}

theorem lower_of_sites {b D B h R k C L : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hR : 0 ≤ R) (hk : 0 < k)
    (hr : 0 < r) (hh : 0 < h) (step : r/2 ≤ (center d A r - t/2)*h)
    (s : Finset α) (z : α → M) {V : α → Set Ω}
    (vac : ∀ i, V i = vacancy X ((center d A r - t/2) / a) r (z i))
    (meas : ∀ i, MeasurableSet (V i)) (hd : 0 ≤ δ)
    (count : ∀ i ∈ s, ∀ n : ℕ, 1 ≤ n →
      ((s.filter (fun j => dist (z i) (z j) < n*h)).card : ℝ) ≤ D * n^d)
    (outer : ∀ i ∈ s, ((s.filter (fun j => dist (z i) (z j) ≤ L)).card : ℝ) *
      exp (-(b*(center d A r - t/2))) ≤ R)
    (pair : ∀ i ∈ s, ∀ j ∈ s, dist (z i) (z j) ≤ L →
      P.real (V i ∩ V j) ≤ B * P.real (V i) *
        exp (-(b*(center d A r - t/2)*min (dist (z i) (z j)/r) 1)))
    (far : ∀ i ∈ s, ∀ j ∈ s, L < dist (z i) (z j) →
      P.real (V i ∩ V j) ≤ (1+δ) * P.real (V i) * P.real (V j))
    (mean : k * exp (t/2) ≤ ∑ i ∈ s, P.real (V i))
    (const : (D * exp (b/2) * shellCost d (b/2) + R) * B / k ≤ C) :
    Lower α P X d A r a C t δ := by
  let near (i j : α) := dist (z i) (z j) ≤ L
  let inst : DecidableRel near := fun i j => inferInstanceAs (Decidable (dist (z i) (z j) ≤ L))
  have hn := shell_nonneg d (b/2)
  refine ⟨s,z,V,near,inst,_,k,vac,meas,hd,?_,?_,?_,hk,const,mean⟩
  · intro i hi
    let W := s.filter (near i)
    refine le_trans (close_sum (d := d) hb hD (mul_nonneg hB (show 0 ≤ P.real (V i) from measureReal_nonneg))
      hr hh step W (fun j => dist (z i) (z j)) (fun j => P.real (V i ∩ V j))
      (fun _ _ => dist_nonneg) ?_ (outer i hi) ?_) ?_
    · intro n hn'
      apply le_trans _ (count i hi n hn')
      apply Nat.cast_le.mpr
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨e,q⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e).1,q⟩
    · intro j hj
      obtain ⟨e,q⟩ := Finset.mem_filter.mp hj
      exact pair i hi j e q
    exact le_of_eq (by ring)
  · exact fun i hi j hj e => far i hi j hj (lt_of_not_ge e)
  positivity

end KiwiLean.S0003.Tail
