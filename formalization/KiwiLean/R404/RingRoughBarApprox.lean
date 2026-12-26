import KiwiLean.R404.RingRoughBarBudget
import KiwiLean.R404.RingRoughBarComposite

/-! Combine the error budgets for a free panel before
taking any limit. The terminal scale may be chosen from any
unbounded set of allowable lengths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {ι : Type} [Fintype ι] {F : ι → Query} {R K m n : ℕ}

theorem bundle_error (F : ι → Query) {δ : ℝ}
    (low : ∀ i, mass (errors ((F i).vote (K*n)) (comb (F i) K m n)) ≤ δ) :
    |mass (Query.panel F (K*n)) - mass (bundle F K m n)| ≤ Fintype.card ι * δ := by
  let A := fun i => errors ((F i).vote (K*n)) (comb (F i) K m n)
  have sub : errors (Query.panel F (K*n)) (bundle F K m n) ⊆ ⋃ i, A i := by
    intro ω e
    by_contra miss
    have eq (i) : ω ∈ (F i).vote (K*n) ↔ ω ∈ comb (F i) K m n := by
      have off : ω ∉ A i := fun h => miss (mem_iUnion.mpr ⟨i,h⟩)
      simp only [A,errors,Set.mem_union,Set.mem_sdiff] at off
      tauto
    simp only [errors,Query.panel,bundle,Set.mem_union,Set.mem_sdiff,Set.mem_ofPred_eq,eq] at e
    tauto
  apply (mass_errors ..).trans
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans
  simpa only [mass,A,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i)

theorem VerticalAverages.approx (pay : VerticalAverages R) (free : Query.Free F)
    (ε : ℝ) (ep : 0 < ε) :
    ∃ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < K ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, |mass (Query.panel F (K*n))-g n| ≤ ε := by
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have coarse := eventually_all.mpr fun i => cheap_comb (F i) dp
  obtain ⟨M,large,ok⟩ := ((eventually_gt_atTop (max 6 R)).and coarse).exists
  obtain ⟨m,read,mp,good⟩ := (Frequently.and_eventually pay
    ((eventually_gt_atTop 0).and (eventually_all.mpr ok))).exists
  obtain ⟨hi,lo⟩ := max_lt_iff.mp large
  obtain ⟨v,t⟩ := bundle_price free (scale mp hi) (Nat.mul_lt_mul_of_pos_right lo mp) read
  refine ⟨M*m,_,v,by positivity,t,?_⟩
  filter_upwards [eventually_all.mpr good] with n hn
  exact (bundle_error F hn).trans sm

#print axioms VerticalAverages.approx

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
