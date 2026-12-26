import KiwiLean.S0003.Maxima

/-! Apply normalized joint representative estimates to the rare-event
criterion. The reference product is only required on the sampled sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

namespace Experiment
variable (E : Experiment α Ω)

lemma product_scaled {g : α → ℝ} (factor : ∀ i ∈ E.grid.sites, E.weight i = E.cap * g i)
    {k : ℕ} {s : Finset α} (hs : s ∈ E.grid.layer k) :
    (∏ i ∈ s, E.weight i) = E.cap ^ k * ∏ i ∈ s, g i := by
  obtain ⟨sub,card⟩ := (E.grid.layer_mem.mp hs).1
  calc
    _ = ∏ i ∈ s, (E.cap * g i) := Finset.prod_congr rfl fun i hi => factor i (sub hi)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, card]

lemma survey_joint {G : Mesh α} {A : α → Set Ω} (h : E.Survey G A)
    {k : ℕ} {s : Finset α} (hs : s ∈ E.grid.layer k) :
    joint E.event s = joint (G.keep A) s := by
  unfold joint
  apply iInter_congr
  intro i
  apply iInter_congr
  intro hi
  exact h.test i ((E.grid.layer_mem.mp hs).1.1 hi)

lemma scale_error {p b q δ : ℝ} (hb : 0 < b) (h : |p / b - q| ≤ δ) :
    |p - b*q| ≤ b*δ := by
  rw [show p - b*q = b * (p / b - q) by field_simp, abs_mul, abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left h hb.le

end Experiment

theorem rates_of_joint {E : ι → Experiment α Ω} {l : Filter ι} {u : ℝ}
    {G : ι → Mesh α} {A : ι → α → Set Ω} {P : ι → Measure Ω}
    {g : ι → α → ℝ}
    (mass : Tendsto (fun i => (E i).mass) l (𝓝 u))
    (total : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ((E i).grid.sites.card:ℝ)*(E i).cap ≤ C)
    (degree : Tendsto (fun i => (E i).degree*(E i).cap) l (𝓝 0))
    (survey : ∀ᶠ i in l, (E i).law = P i ∧ (E i).Survey (G i) (A i))
    (positive : ∀ᶠ i in l, 0 < (E i).cap)
    (factor : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, (E i).weight x = (E i).cap * g i x)
    (far : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k - ∏ x ∈ s, g i x| ≤ ε)
    (near : ∀ k : ℕ, ∃ r : ι → ℝ, Tendsto (fun i => (E i).degree*r i) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 ≤ r i ∧ ∀ s ∈ (E i).grid.layer k, ∀ j ∈ (E i).grid.fringe s,
        (E i).law.real (joint (E i).event (insert j s)) ≤ (E i).cap^k*r i) :
    RareRates E l u := by
  refine ⟨mass,total,degree,?_⟩
  intro k
  let err (i : ι) (s : Finset α) :=
    |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k - ∏ x ∈ s, g i x|
  let e (i : ι) := maxima ((E i).grid.layer k) (err i)
  obtain ⟨r,hr,h⟩ := near k
  refine ⟨e,r,maxima_limit (far k),hr,?_⟩
  filter_upwards [h,survey,positive,factor] with i hi hs hp hf
  have he : 0 ≤ e i := maxima_nonneg _ _
  have hn := hi.1
  refine ⟨he,hn,by positivity,by positivity,?_,hi.2⟩
  intro _ ht
  rw [(E i).survey_joint hs.2 ht, hs.1, (E i).product_scaled hf ht]
  exact Experiment.scale_error (pow_pos hp _) (le_maxima (err i) ht)

end KiwiLean.S0003
