import KiwiLean.R404.Dec26OrdinaryActualListRead
import KiwiLean.R404.Dec26OrdinaryMacroscopicGrid
import KiwiLean.R404.Dec26OrdinaryPaddedListLimits

/-! A genuinely probabilistic consequence: weak subsequential limits of
actual full-hex red lists exist, and they contain only finitely many
nonpadding objects almost surely, uniformly on arbitrary bounded rooms.
No full-loop law, SLE theorem, critical limiting state, or input about
the number of macroscopic components appears in this statement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory Metric TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.OrdinaryListLimit
open scoped ENNReal Topology Classical
attribute [local instance] coordMeas coordBorel

abbrev actualRedLaw (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ) : ProbabilityMeasure (ℕ→PointCloud) :=
  ProbabilityMeasure.map (⟨siteLaw critical,inferInstance⟩:ProbabilityMeasure Config) (trueRedSequence n V fin d)

theorem all_sites_bounded (n L:ℕ) (V:Set Site)(fin:V.Finite)(board:V⊆boxAround 0 (L*(n+1)))
    (d:ℝ)(w:Config)(C:PointCloud)(mem:C∈rawRedBag n V fin d w):
    (C:Set (ℝ×ℝ))⊆closedBall (0:ℝ×ℝ) (2*L+2:ℝ) := by
  obtain ⟨⟨i,hi⟩,rfl⟩:=mem
  intro z hz
  obtain ⟨j,hj,tile⟩:=mem_iUnion₂.mp hz
  have inside : siteRadius (j-0)≤L*(n+1) := board hj.target_mem.2
  have base : cart (scaled (mesh n) 0)=(0:ℝ×ℝ) := by rw [cart_scaled];simp [cartCenter]
  have distle :
      dist (cartCenter (mesh n) j) (0:ℝ×ℝ) ≤ 2*(L:ℝ) := by
    rw [←base,←cart_scaled]
    apply (cart_bound ..).trans
    rw [dist_scaled_eq (mesh_pos n),div_le_iff₀ (mesh_pos n)]
    apply (euclideanRadius_le_two_siteRadius _).trans
    have hh : (siteRadius (j-0):ℝ)≤(L:ℝ)*mesh n := by exact_mod_cast inside
    linarith only [mul_le_mul_of_nonneg_left hh zero_le_two]
  have unit : (1:ℝ)≤mesh n := by exact_mod_cast Nat.succ_pos n
  have tiny : (2/3:ℝ)*(mesh n)⁻¹≤2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (mesh_pos n)];linarith
  exact (dist_triangle z (cartCenter (mesh n) j) 0).trans
    ((add_le_add (cart_tile_close (mesh_pos n) j z tile) distle).trans (by linarith only [tiny]))

theorem real_list_laws (L:ℕ)(V:ℕ→Set Site)(fin:∀n,(V n).Finite)
    (board:∀n,V n⊆boxAround 0 (L*(n+1)))(d:ℝ)(positive:0<d) :
    ∃ (H:ℕ) (Q:ProbabilityMeasure (ℕ→PointCloud)) (k:ℕ→ℕ),
      StrictMono k ∧ Tendsto ((fun n=>actualRedLaw n (V n) (fin n) d) ∘ k) atTop (𝓝 Q) ∧
      (∀ j:ℕ,(Q:Measure (ℕ→PointCloud)) (late cckPad (H*j)) ≤ ENNReal.ofReal ((H:ℝ)*(1/2:ℝ)^j)) ∧
      ∀ᵐ arr ∂(Q:Measure (ℕ→PointCloud)), ∀ᶠ j in atTop,arr j=cckPad := by
  let P := fun n=>actualRedLaw n (V n) (fin n) d
  let S:=closedBall (0:ℝ×ℝ) (2*L+2:ℝ) ∪ (cckPad:Set (ℝ×ℝ))
  have hs : IsCompact S := (isCompact_closedBall _ _).union cckPad.isCompact
  let B:= {c:PointCloud | (c:Set (ℝ×ℝ))⊆S}
  have hb : IsCompact B := NonemptyCompacts.isCompact_subsets_of_isCompact hs
  have support (n): (P n:Measure (ℕ→PointCloud)) {arr|∀j,arr j∈B}ᶜ=0 := by
    have all (w:Config)(j:ℕ) : trueRedSequence n (V n) (fin n) d w j ∈ B := by
      obtain eq | h := serial_on_or_pad n (V n) (fin n) d w j
      · change (serialRead _ j:Set (ℝ×ℝ))⊆S
        rw [eq]; exact subset_union_right
      · exact (all_sites_bounded n L _ (fin n) (board n) d w _ h).trans subset_union_left
    have meas : MeasurableSet {arr : (ℕ → PointCloud) | ∀ j,arr j∈B} := by
      rw [show {arr : (ℕ → PointCloud) | ∀ j,arr j∈B} = ⋂ j, (fun arr : ℕ→PointCloud => arr j) ⁻¹' B by ext arr; simp]
      exact MeasurableSet.iInter (fun j=>hb.isClosed.measurableSet.preimage (measurable_pi_apply j))
    change (siteLaw critical).map (trueRedSequence n (V n) (fin n) d) {arr|∀j,arr j∈B}ᶜ=0
    rw [Measure.map_apply (measurable_true_list n (V n) (fin n) d) meas.compl]
    suffices trueRedSequence n (V n) (fin n) d ⁻¹' {arr|∀j,arr j∈B}ᶜ=∅ by rw [this,measure_empty]
    exact eq_empty_iff_forall_notMem.mpr (fun x hx=> hx (all x))
  obtain ⟨Q,k,hk,weak⟩:=compact_sequence_laws P hb support
  obtain ⟨H,N,_,cap⟩:=uniform_literal_list_count L d positive
  have tail (j): ∀ᶠ n in atTop, (P (k n):Measure (ℕ→PointCloud)) (late cckPad (H*j)) ≤
      ENNReal.ofReal ((H:ℝ)*(1/2:ℝ)^j) := by
    filter_upwards [hk.tendsto_atTop.eventually_ge_atTop N] with n hn
    change (siteLaw critical).map (trueRedSequence (k n) (V (k n)) (fin (k n)) d) (late cckPad (H*j)) ≤ _
    rw [Measure.map_apply (measurable_true_list (k n) (V (k n)) (fin (k n)) d) (late_open cckPad _).measurableSet]
    let m:=k n
    have sub : trueRedSequence m (V m) (fin m) d ⁻¹' late cckPad (H*j) ⊆
        {w|(H*j)<(rawRedBag m (V m) (fin m) d w).carrier.ncard} := by
      rintro w ⟨i,hi,notpad⟩
      change H*j < (rawRedBag m (V m) (fin m) d w).carrier.ncard
      by_contra! h
      exact notpad (serial_off m _ (fin m) d w (h.trans hi))
    have cap' := cap (m+1) (hn.trans (Nat.le_succ m)) (mesh_pos m) _ (fin m) (board m) j
    rw [←ofReal_measureReal (measure_ne_top (siteLaw critical) _)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono sub (measure_ne_top _ _)).trans cap')
  exact ⟨H,Q,k,hk,weak,finite_at_limit cckPad H Q (P ∘ k) weak tail⟩

#print axioms real_list_laws
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end




