import KiwiLean.P6b.BranchInheritance
import KiwiLean.P6b.BranchScore

/-! P6b §§1,3. Projection preserves the lower exponential rate and the
inherited partition, for any fixed codimension. No sign hypothesis on
the limiting logarithmic rate is needed. -/
namespace KiwiLean.P6b.Deletion
open Filter KiwiLean.P6a
open scoped Topology
noncomputable section

theorem projected_exponential {n m U W : ℕ → ℝ} {d u : ℝ}
    (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ j in atTop, n j = m j + d)
    (hvol : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, Real.exp (n j*(u-δ)) ≤ U j)
    (hproj : ∀ᶠ j in atTop, U j ≤ W j) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, Real.exp (m j*(u-δ)) ≤ W j := by
  intro δ hδ
  filter_upwards [hd,hvol (δ/2) (half_pos hδ),hproj,
    hn.eventually (eventually_ge_atTop (d*(δ-u)/(δ/2)))] with j hj hv hp hk
  refine (Real.exp_le_exp.mpr ?_).trans (hv.trans hp)
  rw [show m j = n j-d from eq_sub_iff_add_eq.mpr hj.symm]
  linarith only [(div_le_iff₀ (half_pos hδ)).mp hk]

variable {I : Type} {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
  [∀ j, DecidableEq (V j)] [∀ j, DecidableEq (W j)]

theorem projected_partition_limits
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (e : ∀ j, W j ↪ V j)
    (d : ℕ) {w : I → ℝ} {u : ℝ}
    (hd : ∀ᶠ j in atTop, Fintype.card (V j) = Fintype.card (W j) + d)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (w i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hvol : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Real.exp ((Fintype.card (V j) : ℝ)*(u-δ)) ≤ gridVolume (G j))
    (hproj : ∀ᶠ j in atTop, gridVolume (G j) ≤ gridVolume ((G j).comap (e j))) :
    Tendsto (fun j ↦ (Fintype.card (W j) : ℝ)) atTop atTop ∧
    (∀ i, Tendsto (fun j ↦ partMass (c j ∘ e j) i) atTop (𝓝 (w i))) ∧
    Tendsto (fun j ↦ editRate ((G j).comap (e j)) (c j ∘ e j)) atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Real.exp ((Fintype.card (W j) : ℝ)*(u-δ)) ≤ gridVolume ((G j).comap (e j)) := by
  obtain ⟨hn',hm',he'⟩ := induced_partition_limits G c e d hd hn hm he
  refine ⟨hn',hm',he',projected_exponential (d := (d : ℝ)) hn ?_ hvol hproj⟩
  filter_upwards [hd] with j hj
  exact_mod_cast hj

/-- This lower bound does not depend on the chosen partition: it can
still be used after the exceptional vertices have been reassigned. -/
theorem branch_exponential {H : ℝ → ℝ} {t : ℕ} {p ρ : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j)/graphB t H (G j)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Real.exp ((Fintype.card (V j) : ℝ)*(-H p-δ)) ≤ gridVolume (G j) :=
  exponential_of_score (α := (t : ℝ)/2) (U := fun j ↦ gridVolume (G j))
    (profile_strict h ht hl hu).hasDerivAt.continuousAt
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu) (by positivity)
    hn hx hρ hscore

#print axioms projected_exponential
#print axioms projected_partition_limits
#print axioms branch_exponential
end
end KiwiLean.P6b.Deletion
