import KiwiLean.R398.ReachExterior
import Mathlib.Probability.ConditionalProbability

/-!
# Resampling the interior after conditioning

The failure event of a coupling need not itself be independent of
either input. Refresh the untouched interior with *one* new product
configuration after the coupling. Both conditional marginals are
preserved, and failure now costs an independent short arm.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
noncomputable section

def project (A : Set Site) (ω : Config) : A → Bool := fun x => ω x.val

theorem project_measurable (A : Set Site) : Measurable (project A) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

open scoped Classical in
def joinBits (A : Set Site) (g : ((Aᶜ : Set Site) → Bool) × (A → Bool)) : Config :=
  fun s => if hs : s ∈ A then g.2 ⟨s,hs⟩ else g.1 ⟨s,hs⟩

theorem joinBits_measurable (A : Set Site) : Measurable (joinBits A) := by
  apply Measurable.of_eval
  intro s
  by_cases hs : s ∈ A
  · simp only [joinBits,dite_eq_left hs]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [joinBits,dite_eq_right hs]
    exact (measurable_pi_apply _).comp measurable_fst

def refresh (A : Set Site) (ω ξ : Config) : Config := joinBits A (project Aᶜ ω, project A ξ)

theorem refresh_in {A : Set Site} {s : Site} (hs : s ∈ A) (ω ξ : Config) :
    refresh A ω ξ s = ξ s := by simp [refresh,joinBits,hs,project]

theorem refresh_out {A : Set Site} {s : Site} (hs : s ∉ A) (ω ξ : Config) :
    refresh A ω ξ s = ω s := by simp [refresh,joinBits,hs,project]

theorem refresh_preserves (A : Set Site) :
    MeasurePreserving (fun p : Config × Config => refresh A p.1 p.2)
      ((siteLaw critical).prod (siteLaw critical)) (siteLaw critical) := by
  have hind : iIndepFun (fun (x : Site) (ω : Config) => ω x) (siteLaw critical) :=
    iIndepFun_infinitePi (P := fun _ : Site => bernoulliMeasure true false critical)
      (X := fun _ => id) (fun _ => measurable_id)
  have pair : IndepFun (project Aᶜ) (project A) (siteLaw critical) :=
    iIndepFun.indepFun_set Aᶜ A disjoint_compl_left hind (fun z => measurable_pi_apply z)
  have m₁ := project_measurable Aᶜ
  have m₂ := project_measurable A
  have m := joinBits_measurable A
  have eq : joinBits A ∘ (fun ω : Config => (project Aᶜ ω,project A ω)) = id := by
    funext ω s
    by_cases h : s ∈ A <;> simp [joinBits,project,h]
  refine ⟨m.comp (m₁.prodMap m₂),?_⟩
  change Measure.map (joinBits A ∘ Prod.map (project Aᶜ) (project A)) _ = _
  rw [← Measure.map_map m (m₁.prodMap m₂),← Measure.map_prod_map _ _ m₁ m₂,
    ← pair.map_prod_eq_prod_map_map m₁.aemeasurable m₂.aemeasurable,
    Measure.map_map m (m₁.prodMk m₂),eq,Measure.map_id]

def reachLaw (U : Set Site) (L : ℝ) : Measure Config := cond (siteLaw critical) (reach U L)

theorem refresh_reach {U A : Set Site} {L : ℝ} (fin : U.Finite)
    (sub : A ⊆ disk (L-1)) :
    MeasurePreserving (fun p : Config × Config => refresh A p.1 p.2)
      ((reachLaw U L).prod (siteLaw critical)) (reachLaw U L) := by
  have mp := refresh_preserves A
  let f : Config × Config → Config := fun p => refresh A p.1 p.2
  have eq : f ⁻¹' reach U L = reach U L ×ˢ univ := by
    ext p
    have same := reach_local (U := U) (L := L) (ω := f p) (ν := p.1)
      (fun s hs => refresh_out (fun h => hs.2.not_ge (sub h)) p.1 p.2)
    exact ⟨fun h => ⟨same.mp h,mem_univ _⟩,fun h => same.mpr h.1⟩
  have prod : ((siteLaw critical).restrict (reach U L)).prod (siteLaw critical) =
      ((siteLaw critical).prod (siteLaw critical)).restrict (f ⁻¹' reach U L) := by
    rw [eq,← Measure.prod_restrict,Measure.restrict_univ]
  refine ⟨mp.measurable,?_⟩
  unfold reachLaw ProbabilityTheory.cond
  rw [Measure.prod_smul_left,Measure.map_smul _ mp.measurable.aemeasurable,prod,
    ← Measure.restrict_map mp.measurable (reach_measurable fin _),mp.map_eq]

end
end KiwiLean.R398.Arm
