import KiwiLean.R404.RingRoughFreeMean

/-! Pass first to unrestricted marginals, then to the full
joint law. The approximation may use ever finer common denominators
and is valid on every arithmetic subsequence of those denominators. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} [Fintype ι]

theorem sum_cost (F G : ι → Query) (m n : ℕ) {δ : ℝ}
    (low : ∀ i, mass (errors ((F i).vote m) ((G i).vote n)) ≤ δ) :
    |mass (panel F m) - mass (panel G n)| ≤ Fintype.card ι * δ := by
  let A := fun i => errors ((F i).vote m) ((G i).vote n)
  have sub : errors (panel F m) (panel G n) ⊆ ⋃ i, A i := by
    intro ω e
    by_contra miss
    have eq (i) : ω ∈ (F i).vote m ↔ ω ∈ (G i).vote n := by
      have off : ω ∉ A i := fun h => miss (mem_iUnion.mpr ⟨i,h⟩)
      simp only [A,errors,Set.mem_union,Set.mem_sdiff] at off
      tauto
    simp only [errors,panel,Set.mem_union,Set.mem_sdiff,Set.mem_ofPred_eq,eq] at e
    tauto
  apply (mass_errors ..).trans
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans
  simpa only [mass,A,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i)

theorem GenericAverages.approx (pay : GenericAverages) (F : ι → Query) (ε : ℝ) (ep : 0 < ε) :
    ∃ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < K ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, |mass (panel F (K*n))-g n| ≤ ε := by
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨K,kp,G,free,ok⟩ := ((eventually_gt_atTop (0:ℕ)).and (generic F dp)).exists
  obtain ⟨v,lim⟩ := pay.limit free
  exact ⟨K,_,v,kp,lim,ok.mono fun _ h => (sum_cost F G _ _ h).trans sm⟩

theorem GenericAverages.one (pay : GenericAverages) (T : Query) : Steady T.vote := by
  obtain ⟨D,P,Q,b,h⟩ := T
  have lim : ∃ v, Tendsto (fun n => mass (link D P Q b n)) atTop (𝓝 v) := by
    apply (h.slow b).sparse
    intro ε ep
    let F := fun _ : Unit => (⟨D,P,Q,b,h⟩ : Query)
    obtain ⟨K,g,v,kp,t,ok⟩ := pay.approx F ε ep
    have eq : panel F = event D P Q b := by ext; simp [panel,F,vote]
    rw [eq] at ok
    cases b
    · refine ⟨K,_,_,kp,t.const_sub 1,?_⟩
      filter_upwards [ok] with n hn
      change |mass (link D P Q false (K*n))ᶜ - g n| ≤ ε at hn
      rw [link,mass_compl (path_ms ..)] at hn
      unfold link
      rw [abs_le] at hn ⊢
      constructor <;> linarith
    exact ⟨K,g,v,kp,t,ok⟩
  obtain ⟨v,lv⟩ := lim
  have ok := h.steady lv
  cases b
  · exact ok.neg
  exact ok

theorem GenericAverages.all (pay : GenericAverages) (F : ι → Query) :
    ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) :=
  (panel_steady F (fun i => pay.one (F i))).slow.sparse (pay.approx F)

#print axioms GenericAverages.all
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
