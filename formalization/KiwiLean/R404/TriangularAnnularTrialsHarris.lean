import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R404.TriangularAnnularCandidate

/-! R404 PROOF §3: a geometric family of literal annular open
surrounding circuit tests has independent failures. After any finite
increasing conditioning, the chance of no circuit can only decrease.
The sole estimate supplied for the trials is the usual per-annulus
unconditioned RSW lower bound. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def circuitTestBand (x : Site) (t : ℕ) : Set Site :=
  {z | t/2 ≤ latticeDist x z} ∩ boxAround x t

def openSurroundingCircuit (x : Site) (t : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate x t, C.boundary ⊆ openSites ω}

theorem finite_circuitTestBand (x : Site) (t : ℕ) : (circuitTestBand x t).Finite :=
  (finite_boxAround x t).subset inter_subset_right

theorem readsColors_openSurroundingCircuit (x : Site) (t : ℕ) :
    ReadsColors (circuitTestBand x t) (openSurroundingCircuit x t) := by
  intro ω ω' he
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => (he (show x ∈ circuitTestBand _ _ from
      ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩)).symm.trans (hC hx)⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => (he (show x ∈ circuitTestBand _ _ from
      ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩)).trans (hC hx)⟩

theorem measurableSet_openSurroundingCircuit (x : Site) (t : ℕ) :
    MeasurableSet (openSurroundingCircuit x t) :=
  (readsColors_openSurroundingCircuit x t).measurableSet (finite_circuitTestBand x t)

theorem openSurroundingCircuit_increasing (x : Site) (t : ℕ) :
    IncreasingColors (openSurroundingCircuit x t) := by
  rintro ω ω' ⟨C,hC⟩ he
  exact ⟨C,fun z hz => he z (hC hz)⟩

def annularTrialScale (t k : ℕ) : ℕ := t*4^k

theorem annularTrialScale_mono (t : ℕ) : Monotone (annularTrialScale t) := by
  intro i j h
  exact Nat.mul_le_mul_left _ (pow_right_mono₀ (by norm_num : (1 : ℕ) ≤ 4) h)

private theorem annularTrialScale_gap {t i j : ℕ} (ht : 0 < t) (h : i < j) :
    annularTrialScale t i < annularTrialScale t j / 2 := by
  have hh := annularTrialScale_mono t (Nat.succ_le_of_lt h)
  have he : annularTrialScale t (i+1) = 4*annularTrialScale t i := by
    unfold annularTrialScale
    rw [pow_succ]
    ring
  rw [he] at hh
  have hpos : 0 < annularTrialScale t i := Nat.mul_pos ht (by positivity)
  omega

theorem annularTrialBands_disjoint (x : Site) {t : ℕ} (ht : 0 < t) :
    Pairwise fun i j => Disjoint (circuitTestBand x (annularTrialScale t i))
      (circuitTestBand x (annularTrialScale t j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr fun y hy hy' => by
      have he := annularTrialScale_gap ht h
      have hyU : latticeDist x y ≤ annularTrialScale t i := hy.2
      have hyL : annularTrialScale t j / 2 ≤ latticeDist x y := hy'.1
      omega
  · exact Set.disjoint_left.mpr fun y hy hy' => by
      have he := annularTrialScale_gap ht h
      have hyU : latticeDist x y ≤ annularTrialScale t j := hy'.2
      have hyL : annularTrialScale t i / 2 ≤ latticeDist x y := hy.1
      omega

def anyAnnularTrial (x : Site) (t n : ℕ) : Set Config :=
  ⋃ k : Fin n, openSurroundingCircuit x (annularTrialScale t k.val)

def allTrialBits (x : Site) (t n : ℕ) : Set Site :=
  ⋃ k : Fin n, circuitTestBand x (annularTrialScale t k.val)

theorem finite_allTrialBits (x : Site) (t n : ℕ) : (allTrialBits x t n).Finite :=
  Set.finite_iUnion (fun _ => finite_circuitTestBand x _)

theorem readsColors_anyAnnularTrial (x : Site) (t n : ℕ) :
    ReadsColors (allTrialBits x t n) (anyAnnularTrial x t n) := by
  intro ω ω' he
  have hh (k : Fin n) : ω ∈ openSurroundingCircuit x (annularTrialScale t k.val) ↔
      ω' ∈ openSurroundingCircuit x (annularTrialScale t k.val) :=
    readsColors_openSurroundingCircuit x _ (show Set.EqOn ω ω' _ from
      fun _ h => he (mem_iUnion.mpr ⟨k,h⟩))
  simp only [anyAnnularTrial,mem_iUnion,hh]

theorem anyAnnularTrial_increasing (x : Site) (t n : ℕ) :
    IncreasingColors (anyAnnularTrial x t n) := by
  intro ω ω' hh he
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hh
  exact mem_iUnion.mpr ⟨k,openSurroundingCircuit_increasing x _ hk he⟩

theorem measureReal_noAnnularTrial_le (p : Set.Icc (0 : ℝ) 1) (x : Site)
    {t n : ℕ} (ht : 0 < t) {q : ℝ} (_hq : q ≤ 1)
    (hRSW : ∀ k : Fin n, q ≤ (siteLaw p).real (openSurroundingCircuit x (annularTrialScale t k.val))) :
    (siteLaw p).real (anyAnnularTrial x t n)ᶜ ≤ (1-q)^n := by
  let C (k : Fin n) := openSurroundingCircuit x (annularTrialScale t k.val)
  let μ := siteLaw p
  have hdis (i j : Fin n) (h : i ≠ j) :
      Disjoint (circuitTestBand x (annularTrialScale t i.val)) (circuitTestBand x (annularTrialScale t j.val)) :=
    annularTrialBands_disjoint x ht (fun hh => h (Fin.ext hh))
  have he : (anyAnnularTrial x t n)ᶜ = ⋂ k : Fin n, (C k)ᶜ := by
    unfold anyAnnularTrial
    rw [compl_iUnion]
  rw [he,siteLaw_iInter_eq_prod_of_disjoint_support p (fun k : Fin n =>
    circuitTestBand x (annularTrialScale t k.val)) hdis (fun _ => finite_circuitTestBand x _)
    (fun k => (C k)ᶜ) (fun _ => (readsColors_openSurroundingCircuit x _).compl)]
  calc
    _ ≤ ∏ _k : Fin n, (1-q) := by
      apply Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      intro k _
      rw [measureReal_compl (measurableSet_openSurroundingCircuit x (annularTrialScale t k.val)),probReal_univ]
      linarith only [hRSW k]
    _ = _ := by simp

theorem measureReal_condition_inter_noAnnularTrial_le (p : Set.Icc (0 : ℝ) 1) (x : Site)
    {S : Set Site} {A : Set Config} (hS : S.Finite) (hA : ReadsColors S A) (hi : IncreasingColors A)
    {t n : ℕ} (ht : 0 < t) {q : ℝ} (hq : q ≤ 1)
    (hRSW : ∀ k : Fin n, q ≤ (siteLaw p).real (openSurroundingCircuit x (annularTrialScale t k.val))) :
    (siteLaw p).real (A ∩ (anyAnnularTrial x t n)ᶜ) ≤ (siteLaw p).real A * (1-q)^n :=
  (siteLaw_bad_of_increasing_condition p hS (finite_allTrialBits x t n) hA
    (readsColors_anyAnnularTrial x t n) hi (anyAnnularTrial_increasing x t n)).trans
    (mul_le_mul_of_nonneg_left (measureReal_noAnnularTrial_le p x ht hq hRSW) measureReal_nonneg)

#print axioms annularTrialBands_disjoint
#print axioms measureReal_noAnnularTrial_le
#print axioms measureReal_condition_inter_noAnnularTrial_le

end KiwiLean.R404.Triangular
