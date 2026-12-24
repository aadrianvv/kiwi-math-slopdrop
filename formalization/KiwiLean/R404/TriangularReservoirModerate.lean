import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R404.TriangularReservoirGainMoments
import KiwiLean.R404.TriangularReservoirHighFreq
import KiwiLean.R404.ReservoirCentral

/-! R404: FISHER (5) at its exact scale. Combine the two concrete
geometric gain bounds with the normalized coupling and Markov. The
open/closed planar circuit geometry of selecting a shield, existence
of the monotone resampling coupling, and ordinary arm estimates stay
as separate inputs; the phase window itself is not a premise. -/

noncomputable section

open Set MeasureTheory Filter Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def reservoirCore (center : Site) (t : ℕ) : Finset Site :=
  (finite_boxAround center (t/20)).toFinset

theorem mem_reservoirCore {x center : Site} {t : ℕ} :
    x ∈ reservoirCore center t ↔ latticeDist center x ≤ t/20 := by
  rw [reservoirCore, Set.Finite.mem_toFinset]
  rfl

def resamplingMeanConstant (K : ℝ) : ℝ := 9 * K * (20 : ℝ) ^ armExponent

def resamplingSuccess (m s : ℝ) : ℝ := m^2 / (4*s)

def resamplingUpperConstant (K m s : ℝ) : ℝ :=
  2 * (resamplingMeanConstant K + 1) / resamplingSuccess m s

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Checked moderate-frequency phase coupling of the actual wired mass
law. In the manuscript the input coupling is approximately a quarter
box resampling conditioned on a closed shield; the weighted mass
cutoff and actual phase certificate are derived here. -/
theorem wiredMassLaw_phaseCoupling_of_resampling
    {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site) (p : Set.Icc (0 : ℝ) 1)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hCore : boxAround center (t/20) ⊆ G.interior i)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool))) [IsProbabilityMeasure γ]
    (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    {C : ℝ} (hsecond : Measure.map Prod.snd γ ≤ ENNReal.ofReal C • G.interiorLaw i p)
    (hag : ∀ᵐ w ∂γ, ∀ a : G.interior i, a.val ∉ boxAround center (t/4) → w.1 a = w.2 a)
    (hmon : ∀ᵐ w ∂γ, ∀ a, w.2 a = true → w.1 a = true)
    (hshield : ∀ᵐ w ∂γ, G.ClosedShield i w.2 (reservoirCore center t))
    {K m s : ℝ} (hK : 0 ≤ K) (hm : 0 < m) (hs : 0 < s)
    (harm : ∀ x ∈ G.interior i, (siteLaw p).real (fullPlaneArm x (t/10)) ≤
      K * ((t/10 : ℕ) : ℝ) ^ (-armExponent))
    (hfirstCore : m*(t : ℝ)^volumeExponent ≤
      ∫ ω, (fullPlaneArmCount (reservoirCore center t) (3*t) ω : ℝ) ∂siteLaw p)
    (hsecondCore : (∫ ω, (fullPlaneArmCount (reservoirCore center t) (3*t) ω : ℝ)^2 ∂siteLaw p) ≤
      s*((t : ℝ)^volumeExponent)^2)
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((m/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| * (resamplingUpperConstant K m s * (t : ℝ)^volumeExponent) ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b C (resamplingSuccess m s / 2) := by
  let W := (G.interior i → Bool) × (G.interior i → Bool)
  let M := (t : ℝ)^volumeExponent
  let Q := resamplingMeanConstant K
  let δ := resamplingSuccess m s
  let A := reservoirCore center t
  let loss (w : W) := (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ)
  let F (w : W) := (G.wiredMass i w.1,G.wiredMass i w.2)
  have hfin := (finite_boxAround center t).subset hInterior
  have hM : 0 < M := by
    unfold M
    have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    positivity
  have hQ : 0 ≤ Q := by unfold Q resamplingMeanConstant; positivity
  have hδ : 0 < δ := by unfold δ resamplingSuccess; positivity
  have hA : ∀ x ∈ A, x ∈ G.interior i ∧ ∀ y ∈ G.interior i, latticeDist x y < 3*t := by
    intro x hx
    have hxa := mem_reservoirCore.mp hx
    refine ⟨hCore hxa,fun y hy => ?_⟩
    have hy' : latticeDist center y ≤ t := hInterior hy
    have htri := latticeDist_triangle x center y
    rw [latticeDist_comm x center] at htri
    omega
  have hmean : (∫ w, loss w ∂γ) ≤ Q*M :=
    G.wiredLoss_mean_le_scale ht center hInterior hBoundary p γ hfirst hag hK harm
  have hlower : δ ≤ γ.real {w | (m/2)*M ≤ loss w} :=
    G.wiredLoss_prob_ge_moment_lower hfin A (3*t) hA p γ hfirst hmon hshield hm hs hM hfirstCore hsecondCore
  have hpos : 0 ≤ᵐ[γ] loss := hmon.mono fun w hw => by
    apply sub_nonneg.mpr
    exact_mod_cast Set.ncard_le_ncard (G.wiredCluster_mono hw) (hfin.subset fun _ hx => hx.1)
  have hW := bounded_difference_window_of_mean hM hQ hδ hpos
    (G.wiredLoss_integrable hfin γ) hmean hlower
  let ζ := γ.map F
  have hmeas : Measurable F := ((G.measurable_wiredMass hfin).comp measurable_fst).prodMk
    ((G.measurable_wiredMass hfin).comp measurable_snd)
  let _ : IsProbabilityMeasure ζ := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hmap₁ : Measure.map Prod.fst ζ = G.wiredMassLaw i p := by
    change Measure.map Prod.fst (γ.map F) = _
    rw [Measure.map_map measurable_fst hmeas]
    change γ.map (G.wiredMass i ∘ Prod.fst) = _
    rw [← Measure.map_map (G.measurable_wiredMass hfin) measurable_fst, hfirst, wiredMassLaw]
  have hmap₂ : Measure.map Prod.snd ζ ≤ ENNReal.ofReal C • G.wiredMassLaw i p := by
    change Measure.map Prod.snd (γ.map F) ≤ _
    rw [Measure.map_map measurable_snd hmeas]
    change γ.map (G.wiredMass i ∘ Prod.snd) ≤ _
    rw [← Measure.map_map (G.measurable_wiredMass hfin) measurable_snd, wiredMassLaw,
      ← Measure.map_smul _ (G.measurable_wiredMass hfin).aemeasurable]
    exact Measure.map_mono hsecond (G.measurable_wiredMass hfin)
  have hw' : δ/2 ≤ ζ.real {u : ℕ × ℕ | (m/2)*M ≤ (u.1 : ℝ) - (u.2 : ℝ) ∧
      (u.1 : ℝ) - (u.2 : ℝ) ≤ resamplingUpperConstant K m s * M} := by
    change δ/2 ≤ (γ.map F).real _
    rw [map_measureReal_apply hmeas (Set.to_countable _).measurableSet]
    exact hW
  exact phaseCouplingCertificate_of_size_window hmap₁ hmap₂
    (mul_nonneg (by positivity) hM.le) hθlo hθhi hw'

#print axioms wiredMassLaw_phaseCoupling_of_resampling

end ReservoirGeometry
end KiwiLean.R404.Triangular
