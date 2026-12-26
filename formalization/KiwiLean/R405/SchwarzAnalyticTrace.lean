import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # R405: Schwarz graph germs on the actual invariant curve

Local nonsingular analytic parametrizations generate the Schwarz function by
reflection of the complexified parametrization. The identity principle and the
open mapping theorem then identify the entire forwarded graph germ, even at a
critical point of the map on the curve. -/

namespace KiwiLean.R405
open Set Filter Function Topology Complex
open scoped ComplexConjugate

noncomputable def mirror (f : ℂ → ℂ) : ℂ → ℂ := conj ∘ f ∘ conj

theorem analytic_mirror {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (mirror f) (conj x) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have ht : Tendsto conj (𝓝 (conj x)) (𝓝 x) := by
    simpa using (Complex.continuous_conj.tendsto (conj x))
  filter_upwards [ht.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hf)] with z hz
  exact differentiableAt_conj_conj_iff.mpr hz

theorem mirror_iterate (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (mirror f)^[n] z = mirror (f^[n]) z := by
  induction n generalizing z with
  | zero => simp [mirror]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    change conj (f (conj (conj ((f^[n]) (conj z))))) = conj ((f^[n+1]) (conj z))
    rw [conj_conj,iterate_succ_apply']

/-- Every nonsingular real analytic arc, given by its holomorphic complexification,
has a genuine holomorphic Schwarz germ throughout a real parameter interval. -/
theorem local_schwarz_of_arc {γ : ℂ → ℂ} {x : ℝ} (hγ : AnalyticAt ℂ γ (x:ℂ))
    (hreg : deriv γ (x:ℂ) ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S (γ x) ∧
      ∀ᶠ t : ℝ in 𝓝 x, S (γ t) = conj (γ t) := by
  let v := hγ.hasStrictDerivAt.localInverse γ (deriv γ x) (x:ℂ) hreg
  have hinv : ∀ᶠ z in 𝓝 (x:ℂ), v (γ z)=z := hγ.hasStrictDerivAt.eventually_left_inverse hreg
  have hv : AnalyticAt ℂ v (γ x) := hγ.analyticAt_localInverse hreg
  have hM : AnalyticAt ℂ (mirror γ) (v (γ x)) := by
    rw [hinv.self_of_nhds]; simpa using analytic_mirror hγ
  refine ⟨mirror γ ∘ v,hM.comp hv,?_⟩
  filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually hinv] with t ht
  simp [mirror,ht]

/-- No injectivity of the forwarding map, regular derivative on C, or global
properness is needed for equality of the entire pointed Schwarz graph germs. -/
theorem schwarz_forward_read {C : Set ℂ} {f S : ℂ → ℂ} {x:ℂ} (hx : x∈C)
    (hacc : ∃ᶠ z in 𝓝[≠] x, z∈C) (hmap : MapsTo f C C)
    (href : ∀ z∈C, S z=conj z) (hf : AnalyticAt ℂ f x)
    (hnc : ¬(∀ᶠ z in 𝓝 x, f z=f x)) (hs0 : AnalyticAt ℂ S x)
    (hs1 : AnalyticAt ℂ S (f x)) :
    Filter.map (fun z => (f z,mirror f (S z))) (𝓝 x) =
      Filter.map (fun z => (z,S z)) (𝓝 (f x)) := by
  have hM : AnalyticAt ℂ (mirror f) (S x) := href x hx ▸ analytic_mirror hf
  have hea : (mirror f) ∘ S =ᶠ[𝓝 x] S ∘ f :=
    ((hM.comp hs0).frequently_eq_iff_eventually_eq (hs1.comp hf)).mp
      (hacc.mono fun z hz => by simp [mirror,href z hz,href (f z) (hmap hz)])
  have he : (fun z => (f z,mirror f (S z))) =ᶠ[𝓝 x] (fun z => (z,S z)) ∘ f :=
    hea.mono fun z hz => Prod.ext rfl hz
  have hp : Filter.map f (𝓝 x) = 𝓝 (f x) := le_antisymm hf.continuousAt
    (hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc)
  rw [Filter.map_congr he,←Filter.map_map,hp]

/-- With the literal iterated mirror map, the conclusion is the full germ equality
in equation (2), and not only equality of the ambient point. -/
theorem iterated_schwarz_forward_read {C : Set ℂ} {f S : ℂ → ℂ} (n : ℕ) {x:ℂ} (hx : x∈C)
    (hacc : ∃ᶠ z in 𝓝[≠] x, z∈C) (hmap : MapsTo f C C)
    (href : ∀ z∈C, S z=conj z) (hf : AnalyticAt ℂ (f^[n]) x)
    (hnc : ¬(∀ᶠ z in 𝓝 x, f^[n] z=f^[n] x)) (hs : ∀ z∈C, AnalyticAt ℂ S z) :
    Filter.map (fun z => (f^[n] z,(mirror f)^[n] (S z))) (𝓝 x) =
      Filter.map (fun z => (z,S z)) (𝓝 (f^[n] x)) := by
  simpa only [mirror_iterate] using
    schwarz_forward_read hx hacc (hmap.iterate n) href hf hnc (hs x hx) (hs _ (hmap.iterate n hx))

#print axioms local_schwarz_of_arc
#print axioms iterated_schwarz_forward_read
end KiwiLean.R405