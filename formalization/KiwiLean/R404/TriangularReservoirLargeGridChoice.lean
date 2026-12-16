import KiwiLean.R404.TriangularReservoirLargeMassUniform

/-! Make the choice of grid size and the lower probability uniform
in the fixed enclosing circuit, not only in the scale of a preselected
geometry. Needed for the literal §7(i) quantifier order. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace ReservoirGeometry

set_option maxHeartbeats 500000 in
theorem large_mass_choose_grid_first
    {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k) (B : ℝ) :
    ∃ m : ℕ, ∀ {cCross : ℝ}, 0 < cCross → ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} (G : ReservoirGeometry ι) (i : ι), (G.interior i).Finite →
      ∀ l ≥ 4000*(m+1), ∀ p : Set.Icc (0:ℝ) 1, ∀ o : Site,
        let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
        boxAround o (l/10) ⊆ G.interior i →
        (∀ (x : Site) (L : ℕ), 0 < L → L ≤ 3*t →
          (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ)^(-armExponent)) →
        (∀ x : Site, k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm x (3*t))) →
        (∀ a : ReservoirGridIndex m,
          cCross ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest
            (translatedReservoirArrayCenter o t a) t).event) →
        ∀ (I : Finset Site) (S : ReservoirGridEdge m → Finset Site),
        (∀ e, (S e : Set Site) ⊆ G.interior i) →
        cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest I
          (boxAround (translatedReservoirArrayCenter (m := m+1) o t (0,0)) (t/4))
          (G.interior i)ᶜ).event →
        (∀ e : ReservoirGridEdge m,
          cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (S e)
            (boxAround (translatedReservoirArrayCenter o t e.val.1) (t/4))
            (boxAround (translatedReservoirArrayCenter o t e.val.2) (t/4))).event) →
        c ≤ (G.wiredMassLaw i p).real {n | B*(l:ℝ)^volumeExponent ≤ (n:ℝ)} := by
  classical
  obtain ⟨m,hm⟩ := exists_required_small_box_number hk B
  refine ⟨m,?_⟩
  intro cCross hc
  let cArm := (coreFirstConstant k)^2/(4*coreSecondConstant K)
  let ρ := min cCross cArm
  have hρ : 0 < ρ := lt_min hc (by
    dsimp [cArm]
    exact div_pos (sq_pos_of_pos (coreFirstConstant_pos hk))
      (mul_pos (by norm_num) (coreSecondConstant_pos K)))
  refine ⟨ρ^(Fintype.card (ReservoirGridTest m)),pow_pos hρ _,?_⟩
  intro ι G i hFin l hl p o t hIn hUp hLow hCirc I S hBridge hStart hLinks
  have hmpos : 0 < m+1 := Nat.succ_pos _
  have hℓ : 200*(m+1) ≤ l := (Nat.mul_le_mul_right _ (by decide : 200 ≤ 4000)).trans hl
  have htFloor : (l:ℝ)/(200*((m+1:ℕ):ℝ)) ≤ (t:ℝ) := floor_small_reservoir_scale hmpos hℓ
  have ht20 : 20 ≤ t := by
    have H : (20:ℝ) ≤ (l:ℝ)/(200*((m+1:ℕ):ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      have hh : (4000:ℝ)*((m+1:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
      linarith
    exact_mod_cast H.trans htFloor
  have hScale : 100*(m+1)*t ≤ l := by
    have H : (t:ℝ) ≤ (l:ℝ)/(100*((m+1:ℕ):ℝ)) := Nat.floor_le (by positivity)
    have H' := (le_div_iff₀ (show 0 < 100*((m+1:ℕ):ℝ) by positivity)).mp H
    exact_mod_cast (show (100:ℝ)*((m+1:ℕ):ℝ)*(t:ℝ) ≤ (l:ℝ) from by
      linear_combination H')
  let A (a : ReservoirGridIndex m) := reservoirCore (translatedReservoirArrayCenter o t a) t
  refine G.outer_wiredMass_large_tail_of_literal_grid ht20 o hFin hScale hIn A
    (reservoirCoreThreshold k t) (fun a _ h => mem_reservoirCore.mp h) p I S hBridge hρ.le ?_ (hm l hℓ)
  intro j
  rcases j with (a | a) | (_ | e)
  · exact (min_le_left _ _).trans (hCirc a)
  · exact (min_le_right _ _).trans
      (reservoirCore_test_probability p _ (by omega) hK hk hUp (fun _ _ => hLow _))
  · exact (min_le_left _ _).trans hStart
  · exact (min_le_left _ _).trans (hLinks e)

#print axioms large_mass_choose_grid_first

end ReservoirGeometry
end KiwiLean.R404.Triangular
