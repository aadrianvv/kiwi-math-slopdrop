import KiwiLean.R404.TriangularSiteLawMonotone
import KiwiLean.R404.TriangularShortcutWideBoxGeometry
import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R398.Dec23CriticalColorReversal

/-! R404 SHORTCUTS §5 large-box reduction. Transfer ordinary critical
RSW (through the native record-ring construction) by Boolean monotonicity in the favorable color and take exactly
independent annular trials on separated lattice bands. This requires
no near-critical RSW constant on unbounded physical scales. -/

noncomputable section

open Set Filter Function Metric SimpleGraph MeasureTheory ProbabilityTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology BigOperators

namespace KiwiLean.R404.Triangular.RecordWideBox

def shortcutRingBand (n : ℕ) : Set Site :=
  {z | n/2 ≤ latticeDist 0 z} ∩ boxAround 0 n

def shortcutColorCircuit (n : ℕ) (black : Bool) : Set Config :=
  {ω | ∃ C : AnnularCandidate 0 n, ∀ z ∈ C.boundary, ω z = !black}

theorem readsColors_shortcutColorCircuit (n : ℕ) (black : Bool) :
    ReadsColors (shortcutRingBand n) (shortcutColorCircuit n black) := by
  intro ω ω' he
  have H (ω ω' : Config) (he : EqOn ω ω' (shortcutRingBand n)) :
      ω ∈ shortcutColorCircuit n black → ω' ∈ shortcutColorCircuit n black := by
    rintro ⟨C,hC⟩
    exact ⟨C,fun z hz => (he ⟨C.boundary_lower hz,C.boundary_subset_box hz⟩).symm.trans (hC z hz)⟩
  exact ⟨H ω ω' he,H ω' ω he.symm⟩

theorem finite_shortcutRingBand (n : ℕ) : (shortcutRingBand n).Finite :=
  (finite_boxAround 0 n).subset inter_subset_right

theorem measurableSet_shortcutColorCircuit (n : ℕ) (black : Bool) :
    MeasurableSet (shortcutColorCircuit n black) :=
  (readsColors_shortcutColorCircuit n black).measurableSet (finite_shortcutRingBand n)

theorem shortcutColorCircuit_open_increasing (n : ℕ) : IncreasingColors (shortcutColorCircuit n false) := by
  rintro old new ⟨C,hC⟩ h
  exact ⟨C,fun z hz => h z (hC z hz)⟩

theorem shortcutColorCircuit_black_decreasing (n : ℕ) :
    ∀ ⦃old new⦄, old ∈ shortcutColorCircuit n true → colorBelow old new → new ∈ shortcutColorCircuit n true := by
  rintro old new ⟨C,hC⟩ h
  refine ⟨C,fun z hz => ?_⟩
  change new z = false
  cases hN : new z
  · rfl
  · exact Bool.noConfusion ((h z hN).symm.trans (hC z hz))

def shortcutFavorableBlack (p : Set.Icc (0 : ℝ) 1) : Bool := decide (p < critical)

theorem exists_siteLaw_favorable_shortcutCircuit_lower :
    ∃ (q : ℝ), 0 < q ∧ q ≤ 1 ∧ ∀ (p : Set.Icc (0 : ℝ) 1) (n : ℕ), 20 ≤ n →
      q ≤ (siteLaw p).real (shortcutColorCircuit n (shortcutFavorableBlack p)) := by
  obtain ⟨q,hq,hRSW⟩ := RecordCross.critical_record_rings
  have hWhite (n : ℕ) (hn : 20 ≤ n) : q ≤ (siteLaw critical).real (shortcutColorCircuit n false) :=
    hRSW 0 n hn
  have hBlack (n : ℕ) (hn : 20 ≤ n) : q ≤ (siteLaw critical).real (shortcutColorCircuit n true) := by
    have H : shortcutColorCircuit n true = KiwiLean.R398.flipColors ⁻¹' shortcutColorCircuit n false := by
      ext ω
      constructor
      · rintro ⟨C,hC⟩
        refine ⟨C,fun z hz => ?_⟩
        change (!ω z) = true
        have H : ω z = false := hC z hz
        simp [H]
      · rintro ⟨C,hC⟩
        refine ⟨C,fun z hz => ?_⟩
        change ω z = false
        have H : (!ω z) = true := hC z hz
        cases hZ : ω z with
        | false => rfl
        | true => simp [hZ] at H
    have mp : MeasurePreserving KiwiLean.R398.flipColors (siteLaw critical) (siteLaw critical) :=
      ⟨KiwiLean.R398.measurable_flipColors,KiwiLean.R398.criticalLaw_map_flip⟩
    rw [H,mp.measureReal_preimage (measurableSet_shortcutColorCircuit n false).nullMeasurableSet]
    exact hWhite n hn
  refine ⟨q,hq,(hWhite 20 le_rfl).trans measureReal_le_one,fun p n hn => ?_⟩
  by_cases h : p < critical
  · have he : shortcutFavorableBlack p = true := decide_eq_true h
    rw [he]
    exact (hBlack n hn).trans (siteLaw_real_antitone_of_decreasing h.le
      (measurableSet_shortcutColorCircuit n true) (shortcutColorCircuit_black_decreasing n))
  · have he : shortcutFavorableBlack p = false := decide_eq_false h
    rw [he]
    exact (hWhite n hn).trans (siteLaw_real_mono_of_increasing (le_of_not_gt h)
      (measurableSet_shortcutColorCircuit n false) (shortcutColorCircuit_open_increasing n))

def shortcutWideRingSize (a j : ℕ) : ℕ := 4^(j+1)*a

theorem shortcutWideRingSize_four_le {a i j : ℕ} (h : i < j) :
    4*shortcutWideRingSize a i ≤ shortcutWideRingSize a j := by
  unfold shortcutWideRingSize
  rw [← mul_assoc, mul_comm 4 (4^(i+1)),← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem shortcutWideRingSize_base_le (a j : ℕ) : a ≤ shortcutWideRingSize a j :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem shortcutWideRingSize_base_le_quarter (a j : ℕ) : a ≤ shortcutWideRingSize a j/4 := by
  have H : a ≤ 4^j*a := Nat.le_mul_of_pos_left _ (by positivity)
  have hc : shortcutWideRingSize a j = 4*(4^j*a) := by rw [shortcutWideRingSize,pow_succ]; ring
  rw [hc]
  omega

theorem disjoint_shortcutWideRingBands {a : ℕ} (ha : 0 < a) :
    Pairwise (fun i j => Disjoint (shortcutRingBand (shortcutWideRingSize a i))
      (shortcutRingBand (shortcutWideRingSize a j))) := by
  have H (i j : ℕ) (hij : i < j) :
      Disjoint (shortcutRingBand (shortcutWideRingSize a i)) (shortcutRingBand (shortcutWideRingSize a j)) := by
    apply Set.disjoint_left.2
    intro x hx hy
    have h₁ : latticeDist 0 x ≤ shortcutWideRingSize a i := hx.2
    have h₂ : shortcutWideRingSize a j/2 ≤ latticeDist 0 x := hy.1
    have h₃ := shortcutWideRingSize_four_le (a := a) hij
    have h₄ := ha.trans_le (shortcutWideRingSize_base_le a i)
    omega
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · exact H i j h
  · exact (H j i h).symm

def noWideShortcutRing (p : Set.Icc (0 : ℝ) 1) (a N : ℕ) : Set Config :=
  ⋂ j : Fin N, (shortcutColorCircuit (shortcutWideRingSize a j.val) (shortcutFavorableBlack p))ᶜ

theorem measureReal_noWideShortcutRing_le {q : ℝ}
    (hLower : ∀ (p : Set.Icc (0 : ℝ) 1) (n : ℕ), 20 ≤ n →
      q ≤ (siteLaw p).real (shortcutColorCircuit n (shortcutFavorableBlack p)))
    (p : Set.Icc (0 : ℝ) 1) {a : ℕ} (ha : 20 ≤ a) (N : ℕ) :
    (siteLaw p).real (noWideShortcutRing p a N) ≤ (1-q)^N := by
  let S (j : Fin N) := shortcutRingBand (shortcutWideRingSize a j.val)
  let E (j : Fin N) := shortcutColorCircuit (shortcutWideRingSize a j.val) (shortcutFavorableBlack p)
  have hd : Pairwise (Disjoint on S) :=
    fun _ _ h => disjoint_shortcutWideRingBands ((show 0 < (20 : ℕ) by decide).trans_le ha) (fun h' => h (Fin.ext h'))
  rw [noWideShortcutRing,siteLaw_iInter_eq_prod_of_disjoint_support p S hd
    (fun j => finite_shortcutRingBand _) (fun j => (E j)ᶜ) (fun j => (readsColors_shortcutColorCircuit _ _).compl)]
  calc
    _ ≤ ∏ _j : Fin N, (1-q) := by
      refine Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg) (fun j _ => ?_)
      rw [probReal_compl_eq_one_sub (measurableSet_shortcutColorCircuit _ _)]
      exact sub_le_sub_left (hLower p _ (ha.trans (shortcutWideRingSize_base_le a j.val))) 1
    _ = _ := by simp

/-- All full-plane connections between the targets can be replaced
simultaneously by bounded simple paths except on one small event. -/
theorem eventual_shortcutConnection_bounded_window
    (p : ℝ → Set.Icc (0 : ℝ) 1) {A B : Set PhysicalPlane} {W₀ ε : ℝ}
    (hW₀ : 0 ≤ W₀) (hA : A ⊆ closedBall 0 W₀) (hB : B ⊆ closedBall 0 W₀) (hε : 0 < ε) :
    ∃ W > (0 : ℝ), ∀ᶠ R in atTop, (siteLaw (p R)).real
      {ω | shortcutConnection R A B ω ∧ ¬boundedShortcutConnection R W A B ω} ≤ ε := by
  obtain ⟨q,hq,hq₁,hLower⟩ := exists_siteLaw_favorable_shortcutCircuit_lower
  have hLim : Tendsto (fun n : ℕ => (1-q)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq₁) (by linarith only [hq])
  have hEx : ∀ᶠ N in atTop, (1-q)^N < ε := hLim (Iio_mem_nhds hε)
  obtain ⟨N,hN⟩ := hEx.exists
  let W := 2*(4:ℝ)^N*(21+2*W₀)
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨W,hW,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR₁
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let a := 20+⌈2*R*W₀⌉₊
  have ha : 20 ≤ a := by dsimp [a]; omega
  have ha₁ : (a:ℝ) ≤ 21+2*R*W₀ := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 2*R*W₀ by positivity)
    dsimp [a]
    push_cast
    linarith only [H]
  have hW'a : (a:ℝ)/R ≤ 21+2*W₀ := by
    apply (div_le_iff₀ hR).mpr
    have H : 21 ≤ 21*R := by linarith only [hR₁]
    nlinarith only [ha₁,H]
  have hE (u : Site) (hu : ‖scaledEquilateral R u‖ ≤ W₀) : u ∈ boxAround 0 a := by
    change latticeDist 0 u ≤ a
    rw [latticeDist,sub_zero]
    have H : (siteRadius u:ℝ) ≤ 2*R*W₀ := by
      exact (siteRadius_le_two_R_norm_scaledEquilateral hR u).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hu (by positivity))
    have hA' : 2*R*W₀ ≤ (⌈2*R*W₀⌉₊ : ℝ) := Nat.le_ceil _
    exact (Nat.cast_le.mp (H.trans hA')).trans (by dsimp [a]; omega)
  have hIncl : {ω | shortcutConnection R A B ω ∧ ¬boundedShortcutConnection R W A B ω} ⊆
      noWideShortcutRing (p R) a N := by
    rintro ω ⟨hConn,hNo⟩
    refine mem_iInter.mpr (fun j => ?_)
    rintro ⟨C,hC⟩
    let n := shortcutWideRingSize a j.val
    have hn : 20 ≤ n := ha.trans (shortcutWideRingSize_base_le a j.val)
    have hLimit : n ≤ 4^N*a := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) j.isLt)
    have hWn : 2*(n:ℝ)/R ≤ W := by
      calc
        _ ≤ 2*(4:ℝ)^N*(a:ℝ)/R := by
          exact div_le_div_of_nonneg_right (by rw [mul_assoc]; exact_mod_cast Nat.mul_le_mul_left 2 hLimit) hR.le
        _ = 2*(4:ℝ)^N*((a:ℝ)/R) := mul_div_assoc _ _ _
        _ ≤ W := mul_le_mul_of_nonneg_left hW'a (by positivity)
    have hColor : C.boundary ⊆ openSites ω ∨ Disjoint (openSites ω) C.boundary := by
      cases hBlack : shortcutFavorableBlack (p R)
      · exact Or.inl (fun u hu => by
          change ω u = true
          simpa only [hBlack,Bool.not_false] using hC u hu)
      · refine Or.inr (Set.disjoint_left.2 (fun u hu hc => ?_))
        have hh : ω u = false := by simpa only [hBlack,Bool.not_true] using hC u hc
        exact Bool.noConfusion ((show ω u = true from hu).symm.trans hh)
    have hInside (u : Site) (hu : ‖scaledEquilateral R u‖ ≤ W₀) : u ∈ boxAround 0 (n/4) :=
      (show latticeDist 0 u ≤ a from hE u hu).trans (shortcutWideRingSize_base_le_quarter a _)
    exact hNo (boundedShortcutConnection_of_monochrome_surrounding hR hn hWn C
      (fun x hx => hInside x (by simpa only [mem_closedBall,dist_zero_right] using hA hx))
      (fun y hy => hInside y (by simpa only [mem_closedBall,dist_zero_right] using hB hy)) hColor hConn)
  exact ((measureReal_mono hIncl).trans (measureReal_noWideShortcutRing_le hLower (p R) ha N)).trans hN.le

#print axioms exists_siteLaw_favorable_shortcutCircuit_lower
#print axioms eventual_shortcutConnection_bounded_window

end KiwiLean.R404.Triangular.RecordWideBox
