import KiwiLean.R406.FactorFolded

/-! A real entire function with zeros on two conjugate rays has a folded factor on the positive axis. Squaring retains the full order at zero, even when it is odd. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

theorem infinitely_many {f C : ℂ → ℂ} {u : ℂ}
    (unit : ‖u‖ = 1) (many : Set.Infinite {z | f z = 0})
    (eq : ∀ z, C (u*z) * C (conj u*z) = f z ^ 2) :
    Set.Infinite {z | C z = 0} := by
  intro finite
  apply many
  have inv : u * conj u = 1 := by rw [mul_conj,normSq_eq_norm_sq,unit];simp
  refine ((finite.image (fun z => conj u*z)).union (finite.image (fun z => u*z))).subset ?_
  intro z hz
  have a := eq z
  rw [show f z = 0 from hz, zero_pow (by decide : 2 ≠ 0)] at a
  rcases mul_eq_zero.mp a with h|h
  · exact Or.inl ⟨u*z,h,by dsimp only; rw [←mul_assoc,mul_comm (conj u),inv,one_mul]⟩
  · exact Or.inr ⟨conj u*z,h,by dsimp only; rw [←mul_assoc,inv,one_mul]⟩

theorem two_rays {f : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (unit : ‖u‖ = 1)
    (side : 0 < u.im) (right : 0 < u.re) (p : 0 < ρ) (lt : ρ < 1)
    (d : Differentiable ℂ f) (o : OrderAtMost f ρ) (ne : ∃ a, f a ≠ 0)
    (sf : ∀ z, f (conj z) = conj (f z))
    (many : Set.Infinite {z | f z = 0})
    (rays : ∀ z, f z = 0 → ∃ t : ℝ, 0 ≤ t ∧ (z = u*t ∨ z = conj u*t)) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ OrderAtMost C ρ ∧
      (∀ z, C z = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) ∧ Set.Infinite {z | C z = 0} ∧
      ∀ z, C (u*z) * C (conj u*z) = f z ^ 2 := by
  obtain ⟨m,g,dg,g0,e⟩ := remove_origin d ne
  have sg := transfer_symmetry (P := fun z => z^m) dg.continuous (by fun_prop)
    ⟨1,by simp⟩ sf (fun z => by simp) e
  have og := o.strip_origin dg e
  have mg : Set.Infinite {z | g z = 0} := by
    refine (many.sdiff (finite_singleton 0)).mono ?_
    intro z hz
    have H : f z = 0 := hz.1
    rw [e] at H
    exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hz.2)
  have rg : ∀ z, g z = 0 → ∃ t : ℝ, 0 < t ∧ (z = u*t ∨ z = conj u*t) := by
    intro z hz
    obtain ⟨t,pt,he⟩ := rays z (by rw [e,hz,mul_zero])
    refine ⟨t,lt_of_le_of_ne pt ?_,he⟩
    rintro rfl
    simp at he
    exact g0 (he ▸ hz)
  let G : Paired u := ⟨g,unit,side,right,dg,sg,rg,mg⟩
  have h : MinimalType G.f := (og.below p lt).minimal dg.continuous g0
  have eq (z : ℂ) : G.foldedFactor m (u*z) * G.foldedFactor m (conj u*z) = f z ^ 2 := by
    rw [e]; exact G.folded_eq h m z
  exact ⟨_,G.folded_entire h m,G.folded_order p.le h og m,G.folded_axis h m,
    infinitely_many unit many eq,eq⟩

#print axioms two_rays
end Fold
end KiwiLean.R406
