import KiwiLean.R404.Dec24ShapeRadiusFourier
import KiwiLean.R404.Dec24ShapeSumRecords

/-! R404 / K1613, §4: imposing the actual outer-radius event on a
terminal record does not require arm estimates out to that radius.
The loss is bounded by the shortage of the original exploration,
at its original threshold, for every larger visible lattice circle. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators
namespace KiwiLean.R404.Triangular.ReservoirExploration
variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

theorem terminal_outer_radius_price (hr : 0 < r) (p : Set.Icc (0:ℝ) 1) (k : X.TerminalCode)
    {s : ℕ} (sp : 0 < s) (visible : ∀ z, siteRadius z = s → z ∈ (X.terminalLayout k).exterior)
    (θ : ℝ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (gap : ∀ i ∈ k.2.1, ‖∫ z, latticePhase θ ((X.terminalLayout k).wiredMass i z)
      ∂(X.terminalLayout k).interiorLaw i p‖ ≤ a) :
    ‖∫ ω in X.terminalRecord k ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω},
      latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (siteLaw p).real (X.terminalRecord k ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω}) * a^k.2.1.card := by
  apply (X.terminalLayout k).restricted_radius_phase p (X.measurable_terminalRecord k)
    (fun _ hw _ he => X.terminalRecord_of_agrees hr hw he) _ _ sp visible k.2.1 _
    (fun i _ => X.finite_interior k.1 i) θ a0 a1 gap
  · intro ω hw
    change (X.layout k.1).BoundariesOpen ω
    rw [← hw.1]
    exact X.opened ω
  · intro ω hw
    exact Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp hw.2.1.2)
  · intro ω hw i hi
    rw [← hw.2.2.1] at hi
    exact (Finset.mem_filter.mp hi).2

theorem terminal_radius_bad_add [Countable M] (hr : 0 < r) (p : Set.Icc (0:ℝ) 1)
    {s : ℕ} (rs : r ≤ s)
    (visible : ∀ k : X.TerminalCode, ∀ z, siteRadius z = s → z ∈ (X.terminalLayout k).exterior)
    (θ : ℝ) {κ : ℝ} (kp : 0 ≤ κ) (B : ℝ)
    (gap : ∀ k : X.TerminalCode, ∀ i ∈ k.2.1, ‖∫ z, latticePhase θ ((X.terminalLayout k).wiredMass i z)
      ∂(X.terminalLayout k).interiorLaw i p‖ ≤ Real.exp (-κ)) :
    ‖shellCharacteristic (lastShellMass p (s:ℝ)) θ‖ ≤
      (siteLaw p).real ((X.terminalPartition hr p).badEvent B) +
        (siteLaw p).real (finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume) * Real.exp (-(κ*B)) := by
  let D := {ω : Config | (s:ℝ≥0∞) ≤ clusterRadius ω}
  let T (k : X.TerminalCode) := X.terminalRecord k ∩ D
  let S := finiteShell (terminalShell clusterRadius (s:ℝ)) clusterVolume
  let C := finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume
  let F (ω : Config) := latticePhase θ (clusterVolume ω).toNat
  have dd : MeasurableSet D := measurableSet_le measurable_const measurable_clusterRadius
  have sc : S ⊆ C := by
    rintro ω ⟨⟨h,h'⟩,v⟩
    exact ⟨⟨(ENNReal.ofReal_le_ofReal (by exact_mod_cast rs)).trans h,h'⟩,v⟩
  have cov : (⋃ k, T k) = S := by
    change (⋃ k, X.terminalRecord k ∩ D) = S
    rw [← iUnion_inter,X.terminalRecord_covers]
    exact Set.Subset.antisymm (fun _ h => ⟨⟨by simpa only [D,mem_ofPred_eq,ENNReal.ofReal_natCast] using h.2,h.1.1.2⟩,h.1.2⟩)
      (fun ω h => ⟨sc h, by simpa only [D,mem_ofPred_eq,ENNReal.ofReal_natCast] using h.1.1⟩)
  have pd : Pairwise (Disjoint on T) := fun _ _ h => (X.disjoint_terminalRecord h).mono inter_subset_left inter_subset_left
  have hi : IntegrableOn F S (siteLaw p) :=
    (integrable_latticePhase ((measurable_of_countable ENat.toNat).comp measurable_clusterVolume) θ).integrableOn
  have raw := Shape.countable_marked_shortage (fun k => (X.measurable_terminalRecord k).inter dd) pd cov
    hi (integrable_const (1:ℝ)).integrableOn (fun _ => zero_le_one) (fun k => k.2.1.card)
    (Real.exp_pos (-κ)).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr kp)) ⌈B⌉₊ (m:=0)
    (by intro k; simpa only [Nat.sub_zero,setIntegral_const,smul_eq_mul,mul_one] using!
        X.terminal_outer_radius_price hr p k (hr.trans_le rs) (visible k) θ (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr kp)) (gap k))
  simp only [Nat.sub_zero,setIntegral_const,smul_eq_mul,mul_one] at raw
  have bad : (⋃ i : {k : X.TerminalCode // k.2.1.card < ⌈B⌉₊}, T i.val) ⊆
      (X.terminalPartition hr p).badEvent B := by
    intro ω h
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨⟨i.val,?_⟩,hi'.1⟩
    change (Fintype.card ↥i.val.2.1 : ℝ) < B
    simpa only [Fintype.card_coe] using Nat.lt_ceil.mp i.property
  have pow : (Real.exp (-κ))^⌈B⌉₊ ≤ Real.exp (-(κ*B)) := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil B) kp]
  change ‖shellCharacteristic (measuredShellMass (siteLaw p) _ _) θ‖ ≤ _
  rw [measuredShellCharacteristic_eq (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume]
  exact raw.trans (add_le_add (measureReal_mono bad) (mul_le_mul (measureReal_mono sc) pow
    (pow_nonneg (Real.exp_pos _).le _) measureReal_nonneg))

#print axioms terminal_radius_bad_add
end KiwiLean.R404.Triangular.ReservoirExploration
