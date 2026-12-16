import KiwiLean.R398.CircuitTrialTransfer
import KiwiLean.R398.RadialTrial

/-! Common subprobability of actual outermost trial circuit labels.
A trial crossing to the fixed outer layer must meet any selected
enclosing circuit. Its conditional denominator is compared by the
verified finite RSW extension, not by an assumed ratio. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def trialLabel {n : ℕ} (C : AnnularCandidate (0:Site) n) : Set Config :=
  {ω | AnnularCandidate.select 0 n ω = some C}

def trialSuccess (n : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate (0:Site) n, C.IsOpen ω}

theorem trialLabel_box_local {n : ℕ} (C : AnnularCandidate (0:Site) n) :
    SiteLocal (boxAround 0 n) (trialLabel C) := by
  intro ω ν he
  have hAvail : AnnularCandidate.available 0 n ω = AnnularCandidate.available 0 n ν := by
    ext D
    rw [AnnularCandidate.mem_available,AnnularCandidate.mem_available]
    exact ⟨fun h x hx => (he x (D.boundary_subset_box hx)).symm.trans (h hx),
      fun h x hx => (he x (D.boundary_subset_box hx)).trans (h hx)⟩
  have hs : AnnularCandidate.select 0 n ω = AnnularCandidate.select 0 n ν := by
    simp only [AnnularCandidate.select,hAvail]
  change AnnularCandidate.select 0 n ω = some C ↔ AnnularCandidate.select 0 n ν = some C
  rw [hs]

theorem trialSuccess_local (n : ℕ) : SiteLocal (boxAround 0 n) (trialSuccess n) := by
  intro ω ν he
  simp only [trialSuccess,mem_ofPred_eq]
  exact ⟨fun ⟨C,h⟩ => ⟨C,fun x hx => (he x (C.boundary_subset_box hx)).symm.trans (h hx)⟩,
    fun ⟨C,h⟩ => ⟨C,fun x hx => (he x (C.boundary_subset_box hx)).trans (h hx)⟩⟩

theorem trialSuccess_upper (n : ℕ) : IsUpperSet (trialSuccess n) := by
  rintro ω ν h ⟨C,hC⟩
  refine ⟨C,fun s hs => ?_⟩
  have hh := h s
  change ν s = true
  have hs' : ω s = true := hC hs
  rw [hs'] at hh
  by_contra hn
  rw [Bool.eq_false_of_not_eq_true hn] at hh
  exact (by decide : ¬ true ≤ false) hh

theorem trialSuccess_eq_union (n : ℕ) :
    trialSuccess n = ⋃ C : AnnularCandidate (0:Site) n, trialLabel C := by
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨C,hC⟩
    cases hs : AnnularCandidate.select 0 n ω with
    | none => exact ((AnnularCandidate.select_none_iff.mp hs) _ hC).elim
    | some D => exact ⟨D,hs⟩
  · rintro ⟨D,hD⟩
    exact ⟨D,(AnnularCandidate.select_some_spec hD).1⟩

theorem radialTrialArm_pos {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    0 < (siteLaw critical).real (radialTrialArm L r) := by
  let B := boxAround (0:Site) r
  let S := (finite_boxAround 0 r).toFinset
  have eS (x : Site) : x ∈ S ↔ x ∈ B := by simp [S,B]
  let P := (S : Set Site).pi (fun _ => ({true} : Set Bool))
  have pP : 0 < (siteLaw critical).real P := by unfold P; rw [all_open]; positivity
  have hP : P ⊆ radialTrialArm L r := by
    intro ω hω
    let y : Site := ((r:ℤ),0)
    have h₀ : (0:Site) ∈ B := mem_boxAround_zero.mpr (by simp [siteRadius_zero])
    have hy : siteRadius y = r := by simp [y,siteRadius]
    have hyB : y ∈ B := mem_boxAround_zero.mpr (by rw [hy])
    have w := walk_boxAround h₀ hyB
    refine ⟨0,disk_zero hL,y,hy,?_⟩
    apply w.mono
    intro x hx
    exact ⟨hω x ((eS x).2 hx),hx⟩
  exact pP.trans_le (measureReal_mono hP)

def trialReference (L : ℝ) (n : ℕ) (C : AnnularCandidate (0:Site) n) : ℝ :=
  (siteLaw critical).real (trialLabel C ∩ radialTrialArm L (257*n)) /
    (siteLaw critical).real (radialTrialArm L (257*n))

theorem trialReference_nonneg (L : ℝ) (n : ℕ) (C : AnnularCandidate (0:Site) n) :
    0 ≤ trialReference L n C := div_nonneg measureReal_nonneg measureReal_nonneg

theorem trialReference_mass {n : ℕ} {L c : ℝ} (hL : 0 ≤ L)
    (hc : c ≤ (siteLaw critical).real (trialSuccess n)) :
    c ≤ ∑ C : AnnularCandidate (0:Site) n, trialReference L n C := by
  let μ := siteLaw critical
  let A := radialTrialArm L (257*n)
  have he : trialSuccess n ∩ A =
      ⋃ C : AnnularCandidate (0:Site) n, trialLabel C ∩ A := by
    rw [trialSuccess_eq_union,iUnion_inter]
  have hd : Pairwise (Function.onFun Disjoint (fun C : AnnularCandidate (0:Site) n =>
      trialLabel C ∩ A)) := by
    intro C D hn
    rw [Function.onFun,Set.disjoint_left]
    intro ω hC hD
    have hc : AnnularCandidate.select 0 n ω = some C := hC.1
    have hd : AnnularCandidate.select 0 n ω = some D := hD.1
    exact hn (Option.some.inj (hc.symm.trans hd))
  have mA := (radialTrialArm_local L (257*n)).measurableSet (finite_boxAround _ _)
  have hsum : μ.real (trialSuccess n ∩ A) =
      ∑ C : AnnularCandidate (0:Site) n, μ.real (trialLabel C ∩ A) := by
    rw [he]
    exact measureReal_iUnion_fintype hd (fun _ =>
      ((trialLabel_box_local _).measurableSet (finite_boxAround _ _)).inter mA)
  have hh := critical_harris (finite_boxAround (0:Site) n) (finite_boxAround (0:Site) (257*n))
    (trialSuccess_upper n) (radialTrialArm_upper L _) (trialSuccess_local n) (radialTrialArm_local L _)
  have hp : 0 < μ.real A := radialTrialArm_pos hL _
  simp only [trialReference,← Finset.sum_div]
  exact (le_div_iff₀ hp).2 (hsum ▸ (mul_le_mul_of_nonneg_right hc hp.le).trans hh)

private theorem cond_real_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (mA : MeasurableSet A) :
    (μ[|A]).real B = μ.real (A ∩ B)/μ.real A := by
  rw [measureReal_def,cond_apply mA,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,
    mul_comm,← measureReal_def,← measureReal_def]

theorem trialReference_le_conditioned {p L : ℝ} (hrs : AttachmentRSW p) (hLp : 0 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (hL : disk L ⊆ boxAround 0 n)
    {I : Set Site} (fI : I.Finite) (subI : boxAround 0 (32*n) ⊆ I)
    (boundI : I ⊆ boxAround 0 (256*n)) (C : AnnularCandidate (0:Site) n) :
    p^2 * trialReference L n C ≤
      ((siteLaw critical)[|insideReach I L]).real (trialLabel C) := by
  let μ := siteLaw critical
  let A := insideReach I L
  let D := radialTrialArm L (257*n)
  let T := trialLabel C
  have hs (r : ℕ) (hr : n ≤ r) : boxAround 0 n ⊆ boxAround 0 r :=
    fun _ h => le_trans h hr
  have hL' := hL.trans (hs (32*n) (by omega))
  have hL'' := hL'.trans subI
  have hdA : D ⊆ A := radialTrialArm_subset_insideReach hL'' boundI (by omega)
  have haD : A ⊆ radialTrialArm L (32*n) := insideReach_subset_radialTrialArm hL' subI
  have hb : p^2*μ.real A ≤ μ.real D :=
    (mul_le_mul_of_nonneg_left (measureReal_mono haD) (sq_nonneg _)).trans
      (radialTrialArm_extend_probability hrs hn hL)
  have hposD : 0 < μ.real D := radialTrialArm_pos hLp _
  have hposA := hposD.trans_le (measureReal_mono hdA)
  rw [cond_real_eq_div μ ((insideReach_local I L).measurableSet fI)]
  change p^2*(μ.real (T∩D)/μ.real D) ≤ μ.real (A∩T)/μ.real A
  calc
    _ = μ.real (T∩D)*(p^2/μ.real D) := by ring
    _ ≤ μ.real (T∩D)*(1/μ.real A) := by
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hposD hposA).2 (by simpa using hb)) measureReal_nonneg
    _ ≤ _ := by
      conv_rhs => rw [div_eq_mul_one_div]
      have hmon : T∩D ⊆ A∩T := fun _ h => ⟨hdA h.2,h.1⟩
      exact mul_le_mul_of_nonneg_right (measureReal_mono (μ := μ) hmon) (by positivity)

/-- Each chosen circuit label has the same dominated reference mass
under every admissible enclosing-circuit record. -/
theorem trialReference_le_exterior_record {p L : ℝ} (hrs : AttachmentRSW p) (hLp : 0 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (hL : disk L ⊆ boxAround 0 n)
    {U : Set Site} (fU : U.Finite) (Γ : AnnularCandidate (0:Site) (256*n))
    (subU : Γ.inside ⊆ U) {E : Set Config} (loc : SiteLocal Γ.insideᶜ E)
    (mE : MeasurableSet E) (white : ∀ ω ∈ E, Γ.boundary ⊆ openSites ω)
    (pos : siteLaw critical (reach U L ∩ E) ≠ 0) (C : AnnularCandidate (0:Site) n) :
    p^2 * trialReference L n C ≤ ((reachLaw U L)[|E]).real (trialLabel C) := by
  have h₆₄ : boxAround 0 (256*n/4) ⊆ Γ.inside := Γ.inner_box_inside (by omega)
  have h32 : boxAround 0 (32*n) ⊆ Γ.inside := fun x hx =>
    h₆₄ (mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans (by omega)))
  have h1 : boxAround 0 n ⊆ Γ.inside := fun x hx =>
    h32 (mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hx).trans (by omega)))
  have locC := trialLabel_box_local C
  have mC := locC.measurableSet (finite_boxAround _ _)
  rw [conditional_record_inside_probability fU Γ.property.1 subU (hL.trans h1) loc mE white pos
    (locC.mono h1) mC]
  exact trialReference_le_conditioned hrs hLp hn hL Γ.finite_inside h32 Γ.inside_subset_box C

end
end KiwiLean.R398.Arm
