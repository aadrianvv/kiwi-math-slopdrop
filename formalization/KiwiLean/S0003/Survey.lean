import KiwiLean.S0003.RareMesh

/-! A first thinning picks local representatives of the vacancies.
A set of exceptional labels may then be discarded by a union bound.
The sparse limit performs the second thinning at a larger scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

namespace Experiment
variable (E : Experiment α Ω)

structure Survey (G : Mesh α) (A : α → Set Ω) : Prop where
  subset : E.grid.sites ⊆ G.sites
  test : ∀ i ∈ E.grid.sites, E.event i = G.keep A i

def bill (G : Mesh α) (A : α → Set Ω) :=
  ∑ i ∈ G.sites \ E.grid.sites, E.law.real (A i)

lemma survey_error {G : Mesh α} {A : α → Set Ω} (h : E.Survey G A) :
    E.zero - E.bill G A ≤ E.law.real (noneHit A G.sites) ∧
    E.law.real (noneHit A G.sites) ≤ E.zero := by
  constructor
  · have H : noneHit E.event E.grid.sites ⊆ noneHit A G.sites ∪
        ⋃ i ∈ G.sites \ E.grid.sites, A i := by
      intro ω g
      apply or_iff_not_imp_right.mpr
      intro k
      rw [←G.keep_none A]
      intro i hi b
      by_cases e : i ∈ E.grid.sites
      · exact g i e (by rwa [h.test i e])
      exact k (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,e⟩,b.1⟩)
    have K := ((measureReal_mono (μ := E.law) H).trans (measureReal_union_le _ _)).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    exact sub_le_iff_le_add.mpr K
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω g i hi b
  rw [h.test i hi] at b
  exact g i (h.subset hi) b.1

end Experiment

structure Surveyed (P : ι → Measure Ω) (G : ι → Mesh α) (A : ι → α → Set Ω)
    (l : Filter ι) (u : ℝ) : Prop where
  witness : ∃ E : ι → Experiment α Ω, Sparse E l u ∧
    (∀ᶠ i in l, (E i).law = P i ∧ (E i).Survey (G i) (A i)) ∧
    Tendsto (fun i => (E i).bill (G i) (A i)) l (𝓝 0)

theorem Surveyed.no_vacancy {P : ι → Measure Ω} {G : ι → Mesh α} {A : ι → α → Set Ω}
    {l : Filter ι} {u : ℝ} (h : Surveyed P G A l u) :
    Tendsto (fun i => (P i).real (noneHit (A i) (G i).sites)) l (𝓝 (exp (-u))) := by
  obtain ⟨E,s,d,b⟩ := h.witness
  have H := s.probability_zero
  have K := H.sub b
  rw [sub_zero] at K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' K H
  · filter_upwards [d] with i hi
    rw [←hi.1]
    exact ((E i).survey_error hi.2).1
  filter_upwards [d] with i hi
  rw [←hi.1]
  exact ((E i).survey_error hi.2).2

end KiwiLean.S0003
