import KiwiLean.R404.Dec25CorridorAnnularContinuity

/-! Regular radii require comparison of arm probabilities ONLY for
legitimate separated annuli, never for a touching or inverted annulus.
In particular the published four-arm source on 0  <  2η  <  ρ can be used
without extending its statement to nonexistent rings. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter
open scoped Topology Classical

def wedgeF (f:ℝ → ℝ → ℝ)(r i:ℝ):ℝ:=if i ≤ 0 then 0 else if r ≤ 2*i then 1 else f r i

theorem wedge_monotone (f:ℝ → ℝ → ℝ)
    (bounds:∀r i,0 < i → 2*i < r → 0 ≤ f r i ∧ f r i ≤ 1)
    (nested:∀ r i s j,0 < i → 2*j < s → s ≤ r → i ≤ j → f r i ≤ f s j):
    (∀ i,Antitone (fun r=>wedgeF f r i)) ∧ ∀r,Monotone (wedgeF f r):=by
  constructor
  · intro i a b ab
    by_cases non:i ≤ 0
    · simp [wedgeF,non]
    by_cases hit:b ≤ 2*i
    · simp [wedgeF,non,hit,ab.trans hit]
    by_cases out:a ≤ 2*i
    · simpa only [wedgeF,ite_eq_right non,ite_eq_right hit,ite_eq_left out] using
        (bounds b i (lt_of_not_ge non) (lt_of_not_ge hit)).2
    simpa only [wedgeF,ite_eq_right non,ite_eq_right hit,ite_eq_right out] using
      nested b i a i (lt_of_not_ge non) (lt_of_not_ge out) ab le_rfl
  · intro r i j ij
    by_cases neg:j ≤ 0
    · simp [wedgeF,neg,ij.trans neg]
    by_cases iz:i ≤ 0
    · by_cases rr:r ≤ 2*j
      · simp [wedgeF,neg,iz,rr]
      simpa only [wedgeF,ite_eq_left iz,ite_eq_right neg,ite_eq_right rr] using
        (bounds r j (lt_of_not_ge neg) (lt_of_not_ge rr)).1
    by_cases rr:r ≤ 2*i
    · have rj:r ≤ 2*j:=by linarith
      simp [wedgeF,iz,neg,rr,rj]
    by_cases rj:r ≤ 2*j
    · simpa only [wedgeF,ite_eq_right iz,ite_eq_right rr,ite_eq_right neg,ite_eq_left rj] using
        (bounds r i (lt_of_not_ge iz) (lt_of_not_ge rr)).2
    simpa only [wedgeF,ite_eq_right iz,ite_eq_right rr,ite_eq_right neg,ite_eq_right rj] using
      nested r i r j (lt_of_not_ge iz) (lt_of_not_ge rj) le_rfl ij

theorem regular_true_annuli {I:Type*}[Countable I](F:I → ℝ → ℝ → ℝ)
    (bounds:∀ j r i,0 < i → 2*i < r → 0 ≤ F j r i ∧ F j r i ≤ 1)
    (nested:∀ a r i s j,0 < i → 2*j < s → s ≤ r → i ≤ j → F a r i ≤ F a s j):
    ∃ B:Set ℝ,B.Countable ∧ ∀ρ∉B,∃ E:Set ℝ,E.Countable ∧
     ∀η∉E,0 < η → 2*η < ρ → ∀j,ContinuousAt (fun p:ℝ×ℝ=>F j p.1 p.2) (ρ,η):=by
  obtain ⟨B,hB,good⟩:=regular_radii (fun j=>wedgeF (F j))
    (fun j=>(wedge_monotone (F j) (bounds j) (nested j)).1)
    (fun j=>(wedge_monotone (F j) (bounds j) (nested j)).2)
  refine ⟨B,hB,fun ρ rr=>?_⟩
  obtain ⟨E,hE,ins⟩:=good ρ rr
  refine ⟨E,hE,fun η ei ip gap j=>?_⟩
  have inv: ∀ᶠ p:ℝ×ℝ in 𝓝 (ρ,η), (0 < p.2 ∧ 2*p.2 < p.1):=by
    have U:ContinuousAt (fun p:ℝ×ℝ=>p.2) (ρ,η):=continuous_snd.continuousAt
    have L:ContinuousAt (fun p:ℝ×ℝ=>2*p.2) (ρ,η):=continuous_const.continuousAt.mul U
    have V:ContinuousAt (fun p:ℝ×ℝ=>p.1) (ρ,η):=continuous_fst.continuousAt
    exact (U.eventually_const_lt ip).and (L.eventually_lt V gap)
  apply (ins η ei j).congr
  filter_upwards [inv] with p test
  simp [wedgeF,not_le.mpr test.1,not_le.mpr test.2]

#print axioms regular_true_annuli
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


