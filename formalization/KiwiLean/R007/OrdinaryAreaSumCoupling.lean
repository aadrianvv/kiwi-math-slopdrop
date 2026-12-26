import KiwiLean.R007.OrdinaryAreaSum

/-! Simultaneous sum approximation under every retained wall. Reversing
the sign of the second packet error changes the discrepancy from a
difference to a sum while preserving the original absolute error bills. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockFourier.MacroBridge
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

theorem permanent_sum_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (p : ℕ) (p48 : 48 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    {ι : Type} [Countable ι] {T : ℝ} (t h : ι → ℝ) (_T1 : 1 ≤ T)
    (_length : log ((m : ℝ)+1) ≤ T) (_times : ∀ i, t i ∈ Set.Icc 0 T) (_levels : ∀ i, 0 ≤ h i)
    {y : ℝ}, 0 < y →
    let A := {z : Ω | ∀ i, J (interior T (t i)) z ≤ h i}
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    let d : ℝ := Nat.log 2 m + 1
    Q.real {z | 2*d*y < |wingTotal M mp (permanentGibbsPair J hm mp lim z).swap * sqrt M -
       sqrt 2 * sumRead J m M z.1.2|} ≤
      P.real A * (2*d*(C*sqrt (1*((2*(m:ℝ))^((1/2:ℝ)-1/192))^(2*p)/y^(2*p)))) := by
  obtain ⟨C,c0,S⟩ := permanent_all_packet_budgets J law p p48
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim ι _ T t h T1 length times levels y yp A Q d
  let X := PermanentSample Ω m
  let g := fun (e : Bool) (z : X) (b : PacketIndex m) => permanentWingInput J M e z b
  let v := fun (e : Bool) (z : X) (b : PacketIndex m) => roundedSeedValues (singletonFree b)
      (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
      (fun _ hi => hybrid_heat_cap hm mp lim b hi) (packetHeat M b) (g e z b) (wingSide e (z.2 b))
  let f := fun (e : Bool) (b : PacketIndex m) (k : ℕ) (z : X) =>
    ∑ i ∈ range (packetCount b), rowWeight k (packetStart b) i *
      observedError (packetHeat M b) (packetHeat_pos mp b) (v e z b) (g e z b) i
  have E := S hm mp lim t h T1 length times levels
  choose B path cost using E
  let F := fun (e : Bool) b k z => if e then -f e b k z else f e b k z
  have path' (e : Bool) (b : PacketIndex m) : ∀ᵐ z ∂Q, ∀ k : ℕ,
      |F e b k z| ≤ min 1 ((k:ℝ)/packetStart b) * B e b z := by
    filter_upwards [path e b] with z hz k
    cases e <;> simp only [F, Bool.false_eq_true, ite_false, ite_true, abs_neg] <;> exact hz k
  have G := entire_macro_uniform_coupling Q hm B F (P.real A) C 1 p measureReal_nonneg c0
    zero_le_one path' cost yp
  have R := permanent_white_sum J hm M A
  have incl : {z | 2*d*y < |wingTotal M mp (permanentGibbsPair J hm mp lim z).swap * sqrt M -
      sqrt 2 * sumRead J m M z.1.2|} ≤ᵐ[Q]
      {z | ∃ k : ℕ, 2*d*y < |(∑ b : PacketIndex m, F false b k z) -
        (∑ b : PacketIndex m, F true b k z)|} := by
    filter_upwards [R] with z eq
    intro bad
    refine ⟨m, ?_⟩
    have H (e : Bool) : (∑ b : PacketIndex m, f e b m z) =
        centeredWingMark M mp (unpackPhysical hm (v e z)) * sqrt M - ∑ i, unpackPhysical hm (g e z) i :=
      (unpacked_packet_discrepancy hm mp m (v e z) (g e z)).symm.trans (terminal_discrepancy mp _ _)
    change 2*d*y < |(centeredWingMark M mp (unpackPhysical hm (v true z)) +
      centeredWingMark M mp (unpackPhysical hm (v false z))) * sqrt M -
      sqrt 2 * sumRead J m M z.1.2| at bad
    rw [← eq] at bad
    simp only [F, Bool.false_eq_true, ite_false, ite_true, sum_neg_distrib, sub_neg_eq_add, H]
    rw [sub_add_sub_comm, ← add_mul, add_comm (centeredWingMark _ _ _)]
    exact bad
  exact ((ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae incl)).trans G).trans_eq (by ring)

#print axioms permanent_sum_price
end KiwiLean.R007.BlockApprox
