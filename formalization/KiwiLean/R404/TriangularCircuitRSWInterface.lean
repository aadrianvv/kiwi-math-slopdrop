import KiwiLean.R404.TriangularPlanarShield

/-! R404: precisely the ordinary local closed-circuit input needed
by the moderate frequency proof. Its probability under the full
triangular site law is exactly the probability of the event read in
the central resampling product. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular

/-- Full-plane observation of a closed circuit of the stated annular
geometry. No restriction to a particular reservoir layout. -/
def closedCircuitRSWEvent (center : Site) (t : ℕ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds center ∧
    ∀ x ∈ C.vertices, t/8 ≤ latticeDist center x ∧ latticeDist center x ≤ t/4 ∧ ω x = false}

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

def readCore (i : ι) (D : Set Site) (ω : Config) : G.CoreSite i D → Bool :=
  fun x => ω x.val.val

theorem measurePreserving_readCore (i : ι) (D : Set Site) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (G.readCore i D) (siteLaw p) (G.coreLaw i D p) := by
  have h : MeasurePreserving (fun bits : G.interior i → Bool =>
      fun j : G.CoreSite i D => bits j.val) (G.interiorLaw i p) (G.coreLaw i D p) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _, Measure.infinitePi_map_restrict' _⟩
  exact h.comp (G.measurePreserving_restrictBits i p)

/-- The closed circuit event is a cylinder in the literal central
sites as soon as the reservoir contains that central box. -/
theorem closedCircuitRSWEvent_eq_preimage {i : ι} (center : Site) (t : ℕ)
    (hInner : boxAround center (t/4) ⊆ G.interior i) :
    closedCircuitRSWEvent center t =
      G.readCore i (boxAround center (t/4)) ⁻¹' G.closedAnnularCircuit i center t := by
  ext ω
  constructor
  · rintro ⟨C,hS,hR⟩
    refine ⟨C,hS,fun x hx => (hR x hx).1,?_⟩
    intro x hx
    have h := hR x hx
    exact ⟨hInner h.2.1,h.2.1,h.2.2⟩
  · rintro ⟨C,hS,hR,hclosed⟩
    refine ⟨C,hS,?_⟩
    intro x hx
    obtain ⟨_,h₂,h₃⟩ := hclosed x hx
    exact ⟨hR x hx,h₂,h₃⟩

theorem closedAnnularCircuit_measureReal_eq_siteLaw {i : ι} (hfin : (G.interior i).Finite)
    (center : Site) (t : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (hInner : boxAround center (t/4) ⊆ G.interior i) :
    (G.coreLaw i (boxAround center (t/4)) p).real (G.closedAnnularCircuit i center t) =
      (siteLaw p).real (closedCircuitRSWEvent center t) := by
  have hm := G.measurePreserving_readCore i (boxAround center (t/4)) p
  rw [G.closedCircuitRSWEvent_eq_preimage center t hInner,
    ← map_measureReal_apply hm.measurable (G.measurableSet_closedAnnularCircuit hfin center t),
    hm.map_eq]

/-- FISHER's moderate-frequency certificate obtained solely from
scale-limited ordinary origin-arm estimates and a lower probability
for the actual annular closed-circuit event, once the wired contour
has the prescribed geometric enclosure. -/
theorem wiredMassLaw_phaseCoupling_from_RSW_and_originArm
    {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site) (p : Set.Icc (0 : ℝ) 1)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hInner : boxAround center (t/4) ⊆ G.interior i)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    {c K k : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hk : 0 < k)
    (hRSW : c ≤ (siteLaw p).real (closedCircuitRSWEvent center t))
    (harmUpper : ∀ (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω})
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| *
      (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
        (t : ℝ)^volumeExponent) ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b (1/c)
      (resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2) := by
  have hfin := (finite_boxAround center t).subset hInterior
  have hCore : boxAround center (t/20) ⊆ G.interior i :=
    fun _ hx => hInner (Nat.le_trans hx (show t/20 ≤ t/4 by omega))
  have hCircuit := (G.closedAnnularCircuit_measureReal_eq_siteLaw hfin center t p hInner) ▸ hRSW
  exact G.wiredMassLaw_phaseCoupling_of_originArm_and_closedAnnularCircuit ht center p hInterior hCore
    hBoundary hc hK hk hCircuit harmUpper harmLower hθlo hθhi

#print axioms closedAnnularCircuit_measureReal_eq_siteLaw
#print axioms wiredMassLaw_phaseCoupling_from_RSW_and_originArm

end ReservoirGeometry
end KiwiLean.R404.Triangular
