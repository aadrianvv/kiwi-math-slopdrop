import KiwiLean.R405.AffineNormality
import Mathlib.Algebra.Ring.Parity

/-! # R405: genuine normality on the punctured plane

For a scaling one actual orbit in a compact subset of ℂ avoiding zero suffices.
All subsequential limits constructed below really take punctured-plane values;
in particular a limiting zero multiplier is excluded. Inversion reduces to its
exact two iterates, without treating infinity as an ordinary plane point. -/

namespace KiwiLean.R405
open Set Filter Function Topology

theorem scaling_iterates_normal (c : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0:ℂ) ∉ K) (hn : K.Nonempty) (hf : MapsTo (c*·) K K) (s : ℕ → ℕ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => (c*·)^[s (φ n)]) (a*·) atTop := by
  obtain ⟨x,hx⟩ := hn
  have hx0 : x ≠ 0 := fun h => hK0 (h ▸ hx)
  obtain ⟨p,hp,φ,hφ,H⟩ := hK.tendsto_subseq (x := fun n => c^(s n)*x)
    (fun n => by simpa only [mul_left_iterate_apply] using hf.iterate (s n) hx)
  have hp0 : p ≠ 0 := fun h => hK0 (h ▸ hp)
  let a := p/x
  have H' : Tendsto (fun n => c^(s (φ n))*x) atTop (𝓝 p) := H
  have HA : Tendsto (fun n => c^(s (φ n))) atTop (𝓝 a) := by
    simpa [a,hx0] using H'.div_const x
  refine ⟨a,div_ne_zero hp0 hx0,φ,hφ,?_⟩
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have L : Tendsto (fun w : ℕ × ℂ => a*w.2) l (𝓝 (a*z)) := tendsto_const_nhds.mul tendsto_snd
  have R : Tendsto (fun w : ℕ × ℂ => c^(s (φ w.1))*w.2) l (𝓝 (a*z)) :=
    (HA.comp tendsto_fst).mul tendsto_snd
  simpa only [mul_left_iterate_apply] using
    (L.prodMk_nhds R).mono_right (nhds_le_uniformity (a*z))

/-- Every subsequence of iterates of inversion has a further *constant* subsequence
of whole maps. The limit therefore preserves the punctured plane as well. -/
theorem inversion_iterates_stationary {c : ℂ} (hc : c ≠ 0) (s : ℕ → ℕ) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ (F=id ∨ F=(c/·)) ∧
      (∀ n, (c/·)^[s (φ n)]=F) ∧ (∀ z, z ≠ 0 → F z ≠ 0) := by
  have hi : Function.Involutive (c/·) := by
    intro z
    by_cases hz : z=0
    · simp [hz]
    · field_simp
  by_cases h : ∃ᶠ n in atTop, Even (s n)
  · obtain ⟨φ,hφ,H⟩ := extraction_of_frequently_atTop h
    exact ⟨id,φ,hφ,Or.inl rfl,fun n => hi.iterate_even (H n),fun _ hz => hz⟩
  · have H : ∀ᶠ n in atTop, Odd (s n) := (not_frequently.mp h).mono fun _ hn => Nat.not_even_iff_odd.mp hn
    obtain ⟨φ,hφ,hp⟩ := extraction_of_eventually_atTop H
    exact ⟨(c/·),φ,hφ,Or.inr rfl,fun n => hi.iterate_odd (hp n),fun _ hz => div_ne_zero hc hz⟩

#print axioms scaling_iterates_normal
#print axioms inversion_iterates_stationary
end KiwiLean.R405
