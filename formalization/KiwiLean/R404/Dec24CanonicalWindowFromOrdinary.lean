import KiwiLean.R404.Dec24CanonicalShieldTwoStrips
import KiwiLean.R404.Dec24CanonicalFixedCircuitInputs
import KiwiLean.R404.TriangularPositiveCanonicalRecords
import KiwiLean.R404.Dec24CanonicalFrequencyCore
import KiwiLean.R404.TriangularFixedCircuitLargeGridChoice
import KiwiLean.R404.TriangularCanonicalClosedSides
import KiwiLean.R404.Dec24PureRectangleNative
import KiwiLean.R404.TriangularReservoirGridRSW
import KiwiLean.R404.Dec24CanonicalGridFloor

/-! Simultaneous ordinary uniform-scale suppliers imply the literal
positive record atoms of Section 9. The sole remaining probabilistic
requirements are common strip windows, ordinary arm powers and the
pointwise bias constraint; all geometric and Fourier tests are derived. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Complex RectPivotal
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

/-- The uniform quantifier over each finite colour parameter and scale is
intentional: one eventual threshold and one pair of constants serve every p. -/
def CanonicalOrdinaryWindow (q b K : ℝ) (J lmin : ℕ) : Prop :=
  ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin≤l →
    |(p:ℝ)-1/2| * (l:ℝ)^(3/4:ℝ)≤1 →
    (1/4:ℝ)≤(p:ℝ) ∧ (1/4:ℝ)≤1-(p:ℝ) ∧
    (∃ m : ℕ, 1≤m ∧ 22*l≤J*m ∧ StripWindow p q m ∧ StripWindow (unitInterval.symm p) q m) ∧
    ∀ L : ℕ, 0<L → L≤3*l → b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
      (siteLaw p).real (fullPlaneArm 0 L) ≤ K*(L:ℝ)^(-armExponent)

/-- The large-mass grid parameter is chosen first. Only afterwards do we
increase the fixed aspect ratio, retaining the original strip-window constant. -/
theorem exists_canonical_marginal_tail_of_native_strips {q K b : ℝ} {J lmin : ℕ}
    (hq : 0<q) (hK : 0≤K) (hb : 0<b) (A : ℝ) :
    ∃ (l₀ : ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧
      ∀ {l : ℕ}, l₀≤l → ∀ {p : Set.Icc (0:ℝ) 1},
      (∃ M : ℕ, 1≤M ∧ 22*l≤J*M ∧ StripWindow p q M) →
      (∀ (y : Site) (L : ℕ), 0<L → L≤3*l →
        (siteLaw p).real (fullPlaneArm y L) ≤ K*(L:ℝ)^(-armExponent)) →
      (∀ (y : Site) (L : ℕ), 0<L → L≤3*l →
        b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm y L)) →
      ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        δ ≤ siteLaw p {ω | 4*A*(l:ℝ)^volumeExponent ≤ (C.recenter.fixedInteriorCount seed ω:ℝ)} := by
  obtain ⟨m,Hm⟩ := exists_fixedInterior_large_mass_choose_grid_first hK hb (4*A)
  let Jgrid := max J (2000*(m+1))
  let a := q^(2*Jgrid+1)
  have ha : 0<a := pow_pos hq _
  obtain ⟨c,hc,Hmass⟩ := Hm (lt_min ha (pow_pos ha 4))
  refine ⟨max lmin (4000*(m+1)),ENNReal.ofReal c,by simp [hc.not_ge],?_⟩
  intro l hl p ⟨M,hM,hRange,W⟩ hUpper hLower center C seed hs
  have hl₀ : 4000*(m+1)≤l := (le_max_right _ _).trans hl
  let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  obtain ⟨ht20,hScale,hRatio⟩ := gridFloorEstimates m hl₀
  have ht : t≤l := by
    calc t = 1*t := by simp
         _ ≤ 100*(m+1)*t := Nat.mul_le_mul_right _ (by omega)
         _ ≤ l := hScale
  have hJgrid : 20≤Jgrid := (by omega : 20≤2000*(m+1)).trans (le_max_right _ _)
  have hR : 2*l≤Jgrid*M := (by omega : 2*l≤22*l).trans (hRange.trans (Nat.mul_le_mul_right M (le_max_left _ _)))
  have hratio : 2*l≤Jgrid*(t/4) := hRatio.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  let z : Site := ((l:ℤ)+1,0)
  have h0 : 0∉boxAround z l := by
    rw [boxAround_eq_prod]
    intro HH
    have hh := HH.1.1
    change (l:ℤ)+1-(l:ℤ) ≤ 0 at hh
    omega
  let G := C.recenter.translatedSingleGeometry z h0
  have hI : boxAround z (l/10)⊆G.interior () := by
    intro x hx
    apply C.recenter.box_subset_translatedInterior (by omega : 20≤l)
    exact (show latticeDist z x≤l/10 from hx).trans (by omega)
  have hO : G.interior ()⊆boxAround z l := C.recenter.translatedInterior_subset_box z
  have E := W.gridOrdinary hM ht20 hJgrid hScale hratio hR z hI hO
  have hh := Hmass l hl₀ C.recenter hs p z h0
    (fun y L hL hLt => hUpper y L hL (hLt.trans (Nat.mul_le_mul_left 3 ht)))
    (fun y => hLower y (3*t) (by omega) (Nat.mul_le_mul_left 3 ht)) E.circuit
    (gridStartSites m z t l) (gridBridgeSites z t) E.bridgeInside E.start E.link
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hh

theorem positiveRecordInputs_of_ordinary_windows {q b K : ℝ} {J lmin : ℕ}
    (hq : 0<q) (hq' : q≤1) (hb : 0<b) (hK : 0≤K)
    (hJ : 100≤J) (_hlmin : 20≤lmin) (H : CanonicalOrdinaryWindow q b K J lmin) :
    PositiveRecordInputs := by
  let a := q^(2*J+1)
  have ha : 0<a := pow_pos hq _
  have ha' : a≤1 := pow_le_one₀ hq.le hq'
  let c := a^4
  have hc : 0<c := pow_pos ha _
  have hc' : c≤1 := pow_le_one₀ ha.le ha'
  let b₀ := b*2^(-armExponent)
  have hb₀ : 0<b₀ := mul_pos hb (Real.rpow_pos_of_pos (by norm_num) _)
  let B := 2*reservoirMomentBudgetConstant (c^3) (b₀*c^3) K 368
  have hB : 0≤B := mul_nonneg (by norm_num)
    (reservoirMomentBudgetConstant_pos (by positivity) (by positivity) hK 368).le
  let A := 2*(1+2*B)
  have hA : 0<A := by dsimp [A];positivity
  have hChoose : 1+2*B≤A/2 := by dsimp [A];linarith
  obtain ⟨l₁,δ,hδ,HTail⟩ := exists_canonical_marginal_tail_of_native_strips (J:=J) (lmin:=lmin) hq hK hb A
  obtain ⟨α,hα,D,hD,HF⟩ := exists_canonical_marginal_frequency hK hb hc hc hc ha
  let l₀ := max 24000 (max lmin l₁)
  have h₀ : 24000≤l₀ := le_max_left ..
  have h₁' : lmin≤l₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂' : l₁≤l₀ := (le_max_right _ _).trans (le_max_right _ _)
  apply positiveRecordInputs_of_canonical_ordinary
  refine ⟨l₀,c,b₀,K,A,α,D,δ, (by decide : 2000 ≤ (24000:ℕ)).trans h₀,
    hc,hc',hb₀,hK,hA,hα,hD,hδ,hChoose,?_⟩
  intro k l p hl hNear
  have hl20 : 20≤l := (by omega : 20≤24000).trans (h₀.trans hl)
  obtain ⟨hp,hp',⟨M,hM,hRange,W,dual⟩,arm⟩ := H p (h₁'.trans hl) hNear
  obtain ⟨_,_,circ,bridge,root,closed⟩ := canonicalShield_tests_of_two_strips W dual hq' hM hl20
    (by omega : 40≤J) (by omega : 12*l≤J*M)
  have hUpper (y : Site) (L : ℕ) (hL : 0<L) (hLt : L≤3*l) :
      (siteLaw p).real (fullPlaneArm y L)≤K*(L:ℝ)^(-armExponent) := by
    rw [fullPlaneArm_measureReal_eq_origin];exact (arm L hL hLt).2
  have hLower (y : Site) (L : ℕ) (hL : 0<L) (hLt : L≤3*l) :
      b*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm y L) := by
    rw [fullPlaneArm_measureReal_eq_origin];exact (arm L hL hLt).1
  refine ⟨shieldConfinement_of_rectangle_intersection latticeRectangleCrossingsIntersect_pure (by omega),
    circ,bridge,root,closed k,?_,?_,?_,?_⟩
  · have Hlower := hLower 0 (2*l) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at Hlower
    simpa only [b₀,mul_assoc] using Hlower
  · intro r hr hr'
    rw [←origin_fullPlaneArm_eq_radius hr]
    exact hUpper 0 r hr (by omega)
  · exact HTail (h₂'.trans hl) ⟨M,hM,hRange,W⟩ hUpper hLower
  · intro center C seed hs u hu
    exact HF (h₀.trans hl) p hp hp' C hs
      (fixedCircuitEq15Inputs_of_two_strips W dual hM hJ hl20 hRange arm C.recenter) u hu

#print axioms exists_canonical_marginal_tail_of_native_strips
#print axioms positiveRecordInputs_of_ordinary_windows
end KiwiLean.R404.Triangular
end
