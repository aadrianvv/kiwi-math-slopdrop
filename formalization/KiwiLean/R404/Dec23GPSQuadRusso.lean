import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.FiniteBernoulliRusso

/-! Margulis–Russo for the *literal* finite joint continuum-quad tests on
the scaled infinite triangular mosaic. No inner-boundary, regularity or
rectangular-grid replacement is used. A site counts iff flipping that
site changes this very finite intersection of continuum crossings. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
variable {d : Set (GPSQuad.Quad Plane)}

def around {R : ℝ} (rp : 0<R) (q : GPSQuad.Quad Plane) : Finset Site :=
  ((exact_local_tiles rp).finite (GPSQuad.rectangle q) ((GPSQuad.coe_rectK q) ▸ (GPSQuad.rectK q).isCompact)).toFinset
def aroundAll {R : ℝ} (rp : 0<R) (S : Finset d) : Finset Site := S.biUnion (fun q => around rp q.val)
def qEvent {R : ℝ} (rp : 0<R) (S : Finset d) : Set Config := crossesAll S (⟨R,rp⟩,0)

theorem read_all {R : ℝ} (rp : 0<R) (S : Finset d) {u v : Config}
    (eq : EqOn u v (aroundAll rp S)) : u ∈ qEvent rp S ↔ v ∈ qEvent rp S := by
  apply forall₂_congr
  intro q hq
  apply GPSQuad.tile_reads q.val
  intro i hi
  exact eq (Finset.mem_biUnion.mpr ⟨q,hq,(by simpa only [around,Set.Finite.mem_toFinset] using hi)⟩)

theorem increasing_all {R : ℝ} (rp : 0<R) (S : Finset d) : IncreasingColors (qEvent rp S) := by
  intro a b hb le q hq
  obtain ⟨K,kc,kn,sub,left,right⟩ := hb q hq
  refine ⟨K,kc,kn,fun u hu => ?_,left,right⟩
  obtain ⟨rect,col⟩ := sub hu
  obtain ⟨i,op,ki⟩ := mem_iUnion₂.mp col
  exact ⟨rect,mem_iUnion₂.mpr ⟨i,le i op,ki⟩⟩

def fill (T : Finset Site) (b : T → Bool) (x : Site) : Bool := if h : x ∈ T then b ⟨x,h⟩ else false
def jointMask {R : ℝ} (rp : 0<R) (S : Finset d) : Set (aroundAll rp S → Bool) :=
  fill (aroundAll rp S) ⁻¹' qEvent rp S

theorem finite_preimage {R : ℝ} (rp : 0<R) (S : Finset d) :
    (aroundAll rp S).restrict ⁻¹' jointMask rp S = qEvent rp S := by
  ext x
  exact read_all rp S (by intro i hi; simp [fill,Finset.restrict,(show i ∈ aroundAll rp S from hi)])

theorem increasing_mask {R : ℝ} (rp : 0<R) (S : Finset d) : IncreasingColors (jointMask rp S) := by
  intro a b yes h
  apply increasing_all rp S yes
  intro i op
  by_cases e : i ∈ aroundAll rp S
  · rcases (show b ⟨i,e⟩ = true by simpa [fill,e] using op) with bit
    simpa [fill,e] using h ⟨i,e⟩ bit
  · simp [fill,e] at op

theorem restrict_law (T : Finset Site) (p : GPSMarks.Bias) :
    MeasurePreserving T.restrict (siteLaw p) (finiteColorLaw p) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val),Measure.infinitePi_map_restrict' _⟩

theorem true_law_finite {R : ℝ} (rp : 0<R) (S : Finset d) (p : GPSMarks.Bias) :
    (siteLaw p).real (qEvent rp S) = (finiteColorLaw p).real (jointMask rp S) := by
  rw [← finite_preimage rp S,← map_measureReal_apply (restrict_law _ p).measurable (Set.to_countable _).measurableSet,
    (restrict_law _ p).map_eq]

def siteFlip (E : Set Config) (i : Site) := {w : Config | ¬ (w∈E ↔ Function.update w i (!w i) ∈ E)}

private theorem different_site {α : Type*} (i j : α) (h : j≠i) (v : α → Bool) : flipAt i v j=v j := by
  unfold flipAt
  exact Function.update_of_ne h _ _

theorem actual_pivotal {R : ℝ} (rp : 0<R) (S : Finset d) (i : aroundAll rp S) :
    (aroundAll rp S).restrict ⁻¹' pivotal (jointMask rp S) i = siteFlip (qEvent rp S) i.val := by
  ext w
  have E (w : Config) : (aroundAll rp S).restrict w ∈ jointMask rp S ↔ w ∈ qEvent rp S := by
    change w ∈ (aroundAll rp S).restrict ⁻¹' jointMask rp S ↔ _
    rw [finite_preimage]
  have F : flipAt i ((aroundAll rp S).restrict w) = (aroundAll rp S).restrict (Function.update w i.val (!w i.val)) := by
    funext j
    by_cases h : j=i
    · subst j; simp [flipAt,Finset.restrict]
    · have h' : j.val ≠ i.val := fun e => h (Subtype.ext e)
      rw [different_site i j h]
      simp only [Finset.restrict,Function.update_of_ne h']
  change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
  rw [F,E,E]

/-- Difference of true physical joint crossing probabilities is exactly
bias change times the summed single-site influence at an intermediate bias. -/
theorem physical_joint_russo {R : ℝ} (rp : 0<R) (S : Finset d) (u v : GPSMarks.Bias) (uv : (u:ℝ)<(v:ℝ)) :
    ∃ p : GPSMarks.Bias, (p:ℝ) ∈ Ioo (u:ℝ) (v:ℝ) ∧
      (siteLaw v).real (qEvent rp S) - (siteLaw u).real (qEvent rp S) =
      ((v:ℝ)-(u:ℝ)) * ∑ i : aroundAll rp S, (siteLaw p).real (siteFlip (qEvent rp S) i.val) := by
  obtain ⟨p,hp,e⟩ := finiteColorLaw_diff_russo (jointMask rp S) (increasing_mask rp S) u v uv
  refine ⟨p,hp,?_⟩
  rw [true_law_finite rp S v,true_law_finite rp S u,e]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← actual_pivotal,← map_measureReal_apply (restrict_law _ p).measurable (Set.to_countable _).measurableSet,
    (restrict_law _ p).map_eq]

#print axioms physical_joint_russo
end KiwiLean.R404.Triangular.GPSPlane
