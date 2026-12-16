import KiwiLean.R404.TriangularFreshTrialGeometry
import KiwiLean.R404.FiniteBernoulliHarris

/-! R404: derive the fresh-strip success probability from the three
ordinary finite RSW events via the proved Bernoulli Harris inequality.
The deterministic full-strip-to-fresh transfer prevents charging any
probability for requiring fresh sites to connect to a prescribed path. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular

def colorsOnLaw (S : Set Site) (p : Set.Icc (0 : ℝ) 1) : Measure (S → Bool) :=
  Measure.infinitePi (fun _ : S => bernoulliMeasure true false p)

instance (S : Set Site) (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (colorsOnLaw S p) := by
  unfold colorsOnLaw
  infer_instance

def readColors (S : Set Site) (ω : Config) : S → Bool := fun x => ω x.val

theorem measurePreserving_readColors (S : Set Site) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (readColors S) (siteLaw p) (colorsOnLaw S p) :=
  ⟨Measurable.of_eval fun x => measurable_pi_apply x.val, Measure.infinitePi_map_restrict' _⟩

def localOpenSites (S : Set Site) (bits : S → Bool) : Set Site :=
  {x | ∃ hx : x ∈ S, bits ⟨x,hx⟩ = true}

theorem localOpenSites_mono {S : Set Site} {old new : S → Bool} (h : colorBelow old new) :
    localOpenSites S new ⊆ localOpenSites S old :=
  fun _ ⟨hx,hh⟩ => ⟨hx,h _ hh⟩

theorem localOpenSites_read (S : Set Site) (ω : Config) :
    localOpenSites S (readColors S ω) = openSites ω ∩ S := by
  ext x
  exact ⟨fun ⟨hx,ho⟩ => ⟨ho,hx⟩,fun ⟨ho,hx⟩ => ⟨hx,ho⟩⟩

def stripTrialDomain (t : ℕ) (column : ℤ) (peak : Site) : Set Site :=
  boxAround peak (16*t) ∩ wideStrip t column

theorem finite_stripTrialDomain (t : ℕ) (column : ℤ) (peak : Site) :
    (stripTrialDomain t column peak).Finite :=
  (finite_boxAround _ _).subset inter_subset_left

def smallCircuitTrial (S : Set Site) (z : Site) (t : ℕ) : Set (S → Bool) :=
  {bits | ∃ D : AnnularCandidate z t, D.boundary ⊆ localOpenSites S bits}

def largeCircuitTrial (S : Set Site) (peak : Site) (t : ℕ) : Set (S → Bool) :=
  {bits | ∃ C : LatticeCycle, C.Surrounds peak ∧
    (∀ x ∈ C.vertices, 9*t ≤ latticeDist peak x ∧ latticeDist peak x ≤ 11*t) ∧
    C.vertices ⊆ localOpenSites S bits}

def bridgeWalkTrial (S : Set Site) (peak z : Site) (t : ℕ) : Set (S → Bool) :=
  {bits | ∃ x ∈ boxAround z (t/4), ∃ y ∉ boxAround peak (11*t), Walk (localOpenSites S bits) x y}

theorem smallCircuitTrial_increasing (S : Set Site) (z : Site) (t : ℕ) :
    IncreasingColors (smallCircuitTrial S z t) := by
  rintro old new ⟨D,hD⟩ h
  exact ⟨D,hD.trans (localOpenSites_mono h)⟩

theorem largeCircuitTrial_increasing (S : Set Site) (peak : Site) (t : ℕ) :
    IncreasingColors (largeCircuitTrial S peak t) := by
  rintro old new ⟨C,hC,hAnn,hOpen⟩ h
  exact ⟨C,hC,hAnn,hOpen.trans (localOpenSites_mono h)⟩

theorem bridgeWalkTrial_increasing (S : Set Site) (peak z : Site) (t : ℕ) :
    IncreasingColors (bridgeWalkTrial S peak z t) := by
  rintro old new ⟨x,hx,y,hy,hw⟩ h
  exact ⟨x,hx,y,hy,hw.mono (localOpenSites_mono h)⟩

/-- Independent bit law on the upper component of a single strip. -/
theorem freshAttachment_lower_of_three_RSW_tests
    {n : ℕ} (hn : 0 < n) (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    {t : ℕ} (ht : 20 ≤ t) (column : ℤ) (top : ℝ) (peak z : Site)
    (hp : peak ∈ Set.range u) (hcol : |peak.1-column| ≤ 2*(t : ℤ))
    (hclose : latticeDist peak z ≤ 5*t)
    (hout : ∃ a ∈ Set.range u, a ∉ boxAround peak (11*t))
    (hFresh : boxAround z t ⊆ aboveCrossing u t column top)
    (p : Set.Icc (0 : ℝ) 1)
    {c₁ c₂ c₃ : ℝ} (_h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hs : c₁ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (smallCircuitTrial (stripTrialDomain t column peak) z t))
    (hl : c₂ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (largeCircuitTrial (stripTrialDomain t column peak) peak t))
    (hb : c₃ ≤ (colorsOnLaw (stripTrialDomain t column peak) p).real
      (bridgeWalkTrial (stripTrialDomain t column peak) peak z t)) :
    c₁*c₂*c₃ ≤ (colorsOnLaw (aboveCrossing u t column top) p).real
      (freshAttachmentEvent u t column top z) := by
  let S := stripTrialDomain t column peak
  let A := smallCircuitTrial S z t
  let B := largeCircuitTrial S peak t
  let C := bridgeWalkTrial S peak z t
  let _ : Fintype S := (finite_stripTrialDomain t column peak).fintype
  let μ := colorsOnLaw S p
  have hpos : c₁*c₂*c₃ ≤ μ.real A * μ.real B * μ.real C :=
    mul_le_mul (mul_le_mul hs hl h₂ measureReal_nonneg) hb h₃ (by positivity)
  have hh : μ.real A * μ.real B * μ.real C ≤ μ.real (A ∩ B ∩ C) :=
    finiteColorLaw_harris_three p
      (smallCircuitTrial_increasing S z t) (largeCircuitTrial_increasing S peak t)
      (bridgeWalkTrial_increasing S peak z t)
  have hmap : (siteLaw p).real (readColors S ⁻¹' (A ∩ B ∩ C)) = μ.real (A ∩ B ∩ C) := by
    rw [← map_measureReal_apply (measurePreserving_readColors S p).measurable
      (Set.to_countable _).measurableSet,(measurePreserving_readColors S p).map_eq]
  have hsub : readColors S ⁻¹' (A ∩ B ∩ C) ⊆ fullStripAttachmentTest t column peak z := by
    intro ω hω
    have hω' : readColors S ω ∈ A ∩ B ∩ C := hω
    obtain ⟨⟨⟨D,hD⟩,⟨L,hL,hAnn,hLo⟩⟩,⟨x,hx,y,hy,hw⟩⟩ := hω'
    have hU : localOpenSites S (readColors S ω) ⊆ openSites ω ∩ wideStrip t column := by
      rw [localOpenSites_read]
      exact fun _ hh => ⟨hh.1,hh.2.2⟩
    exact ⟨D,L,hD.trans (hU.trans inter_subset_left),hL,hAnn,
      hLo.trans (hU.trans inter_subset_left),x,hx,y,hy,hw.mono hU⟩
  have hsub' := hsub.trans (fullStripAttachmentTest_subset_fresh hn u hu ht column top peak z
    hp hcol hclose hout hFresh)
  have hmap' : (siteLaw p).real (readColors (aboveCrossing u t column top) ⁻¹'
      freshAttachmentEvent u t column top z) =
      (colorsOnLaw (aboveCrossing u t column top) p).real (freshAttachmentEvent u t column top z) := by
    rw [← map_measureReal_apply (measurePreserving_readColors (aboveCrossing u t column top) p).measurable
      (measurableSet_freshAttachmentEvent u t column top z),
      (measurePreserving_readColors (aboveCrossing u t column top) p).map_eq]
  exact (hpos.trans hh).trans (hmap ▸ ((measureReal_mono hsub' (measure_ne_top _ _)).trans_eq hmap'))

#print axioms freshAttachment_lower_of_three_RSW_tests

end KiwiLean.R404.Triangular
