import KiwiLean.R404.Dec23GPSUnstablePivotCost
import KiwiLean.R404.Dec23GPSQuadRusso
import KiwiLean.R404.Dec23GPSIndependentPhysicalClocks

/-! The finite instability sum bounds discrepancies over the whole physical
time interval [0,T]. Both the true and truncated crossings are the literal
triangular closed-mosaic observables on each tested quad. The initial
importance mask may depend on the complete critical field; no independence
between an individual site's importance and its initial color is used. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSCutoff
variable {d : Set (GPSQuad.Quad Plane)}

def atCutoff (initial : Config) (clock : Marks) (keep : Set Site) (b : Bias) : Config :=
  fun i => initial i || @decide (i ∈ keep ∧ clock i≤b) (Classical.propDecidable _)

theorem atCutoff_full {r t : ℝ} (hr : 0≤r) (ht : 0≤t) (m : Marks) :
    process r hr m t = atCutoff (splitField m).1 (splitField m).2 univ (activatedBias r t hr ht) := by
  rw [process_from_split]
  funext i
  simp [signedStep,not_lt.mpr ht,atCutoff,threshold]

theorem activated_mono {r t u : ℝ} (hr : 0≤r) (ht : 0≤t) (hu : 0≤u) (h : t≤u) :
    activatedBias r t hr ht≤activatedBias r u hr hu := by
  change 1-Real.exp (-(r*t))≤1-Real.exp (-(r*u))
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hr))) _

def physicalDiscrepancy {R : ℝ} (rp : 0<R) (S : Finset d) {r T : ℝ} (hr : 0≤r)
    (keep : Config → Set Site) : Set Marks :=
  {m | ∃ t, ∃ ht : t∈Icc (0:ℝ) T,
    ¬(process r hr m t∈qEvent rp S ↔
      atCutoff (splitField m).1 (splitField m).2 (keep (splitField m).1) (activatedBias r t hr ht.1)∈qEvent rp S)}

def candidate {R : ℝ} (rp : 0<R) (S : Finset d) (keep : Config → Set Site) (q : Bias)
    (v : Config × Marks) := discrepancy (jointMask rp S) ((aroundAll rp S).restrict v.1)
      ((↑) ⁻¹' keep v.1) ((aroundAll rp S).restrict (configuration q v.2))

theorem physical_discrepancy_subset {R : ℝ} (rp : 0<R) (S : Finset d) {r T : ℝ} (hr : 0≤r) (hT : 0≤T)
    (keep : Config → Set Site) :
    physicalDiscrepancy (T:=T) rp S hr keep ⊆ splitField ⁻¹' {v | candidate rp S keep (activatedBias r T hr hT) v} := by
  rintro m ⟨t,ht,bad⟩
  let F := aroundAll rp S
  let w := (splitField m).1
  let u := (splitField m).2
  let q := activatedBias r T hr hT
  let b := activatedBias r t hr ht.1
  have E (a : Config) : F.restrict a∈jointMask rp S ↔ a∈qEvent rp S := by
    change a∈(aroundAll rp S).restrict ⁻¹' jointMask rp S ↔ _
    rw [finite_preimage]
  have sub : b≤q := activated_mono hr ht.1 hT ht.2
  have act (k : Set Site) : allowed (F.restrict w) (F.restrict (configuration q u)) (F.restrict (atCutoff w u k b)) := by
    intro i ne
    change threshold q (u i)=true
    by_cases cond : i.val∈k ∧ u i.val≤b
    · exact decide_eq_true (cond.2.trans sub)
    · apply False.elim (ne ?_)
      simp only [Finset.restrict, atCutoff,cond,decide_false,Bool.or_false]
  refine ⟨F.restrict (atCutoff w u univ b),F.restrict (atCutoff w u (keep w) b),act _,act _,?_,?_⟩
  · intro j hk
    have H : j.val∈keep w := hk
    simp [F,Finset.restrict,atCutoff,H]
  · intro e
    apply bad
    rw [atCutoff_full hr ht.1]
    exact (E _).symm.trans (e.trans (E _))

def risk {R : ℝ} (rp : 0<R) (S : Finset d) (q : Bias) (keep : Config → Set Site)
    (w : Config) (i : aroundAll rp S) : ℝ := (finiteColorLaw q).real
      {a | i.val ∉ keep w ∧ possible (jointMask rp S) ((aroundAll rp S).restrict w) i a}

theorem conditional_discrepancy_bound {R : ℝ} (rp : 0<R) (S : Finset d) (keep : Config → Set Site)
    (q : Bias) (w : Config) :
    markLaw.real {u | candidate rp S keep q (w,u)} ≤ q.val * ∑ i, risk rp S q keep w i := by
  let F := aroundAll rp S
  let E := {a | discrepancy (jointMask rp S) (F.restrict w) ((↑) ⁻¹' keep w) a}
  have P := (restrict_law F q).comp (measurePreserving_configuration q)
  change markLaw.real ((F.restrict ∘ configuration q) ⁻¹' E) ≤ _
  rw [← map_measureReal_apply P.measurable (Set.to_countable E).measurableSet,P.map_eq]
  exact discrete_cutoff_bound (jointMask rp S) (F.restrict w) ((↑) ⁻¹' keep w) q

#print axioms physical_discrepancy_subset
#print axioms conditional_discrepancy_bound
end KiwiLean.R404.Triangular.GPSPlane
