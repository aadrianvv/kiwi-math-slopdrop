import KiwiLean.R406.VorosGreatest

/-! At the greatest subsolution every finite phase inequality is tight. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


namespace Kernel
variable {ψ : ℝ → ℝ} (k : Kernel ψ) {n : ℕ}
include k

theorem finite_system {δ : ℝ} (hp : 0 ≤ δ) (n : ℕ) :
    ∃ U : Fin n → ℝ, (∀ i, 0 < U i) ∧ StrictMono U ∧
      ∀ i, row ψ U i = target δ i := by
  obtain ⟨U,⟨up,b⟩,max⟩ := k.greatest hp n
  have E (i : Fin n) : row ψ U i = target δ i := by
    refine (b i).eq_or_lt.resolve_right fun l => ?_
    have a : ∀ᶠ t : ℝ in 𝓝 (U i), eval ψ U t < target δ i :=
      (k.eval_cont U).continuousAt.eventually (gt_mem_nhds l)
    obtain ⟨t,ht,pt⟩ := ((a.filter_mono
      (show 𝓝[>] (U i) ≤ 𝓝 (U i) from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    change U i < t at pt
    let V := Function.update U i t
    have le : U ≤ V := by
      intro j
      by_cases e : j = i
      · subst j; simpa [V] using pt.le
      simp [V,e]
    have m : V ∈ feasible ψ δ := by
      refine ⟨fun j => (up j).trans_le (le j),fun j => ?_⟩
      have vp := (up j).le.trans (le j)
      apply (k.eval_le up le vp).trans
      by_cases e : j = i
      · subst j; simpa only [V,Function.update_self] using ht.le
      simpa only [V,Function.update_of_ne e] using (show eval ψ U (U j) ≤ _ from b j)
    exact pt.not_ge (by simpa only [V,Function.update_self] using max m i)
  refine ⟨U,up,?_,E⟩
  intro i j ij
  by_contra! contra
  have cmp : row ψ U j ≤ row ψ U i :=
    add_le_add contra (Finset.sum_le_sum fun l _ =>
      k.strict.monotone (div_le_div_of_nonneg_right contra (up l).le))
  rw [E,E] at cmp
  exact (target_mono δ (show i.val < j.val from ij)).not_ge cmp

end Kernel
end Voros
end KiwiLean.R406
