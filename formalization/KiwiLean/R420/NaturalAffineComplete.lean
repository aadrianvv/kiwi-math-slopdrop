import KiwiLean.R420.NaturalHRInduction
import KiwiLean.R420.PhysicalEndpoints
import KiwiLean.R420.CircuitSupportTransport
import KiwiLean.R420.CircuitSparkFrame

/-! Natural affine reconstruction in every even dimension, with no
generic-coordinates restriction. The angular HR induction has no
external geometric oracle: it uses the actual simplex start, exact
local signed index change, finite positive-support path, and the
normalized nongeneric limiting theorem. -/
noncomputable section
namespace KiwiLean.R420
open Wall Origin P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module
set_option autoImplicit false
universe u

theorem generic_hr_step (e : ℕ) (he : 1≤e) (lower : HRIn.{u} e) :
    GenericHRIn.{u} (e+1) := by
  classical
  intro V _ _ _ Δ θ generic
  obtain ⟨spark,z,p,full⟩ := generic
  have dim := Section.dim full
  let R := DualPivot.RowFrame.ofFullSpark θ dim (fun f => spark f)
  have enough : e+1≤Fintype.card V := by
    have h := Submodule.finrank_le (Submodule.span ℝ (Set.range θ))
    simpa [dim,finrank_pi] using h
  obtain ⟨a,pos,simple,good⟩ := initial_goodAt R dim (by omega) z enough
  have ip := Section.interpolate p z
  have ones := ones_simple R dim p z ip
  have h := actual_support_transport R dim rfl (by omega) lower (negative_row_center z)
    a 1 ⟨pos,simple⟩ ⟨fun _=>one_pos,ones⟩ good
  exact hr_of_good_ones R dim p z full rfl lower h

theorem polytopal_hr_all : ∀ d, HRIn.{u} d :=
  hr_induction_from_generic_steps generic_hr_step

variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : Complex V} {p q : V → Fin d → ℝ}

/-- The precise ranked stress-generation identity, in the given natural
coordinates, in every even dimension at the middle degree. -/
theorem full_natural_affine_recovery (hs : 2≤s) (hd : d=2*s)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (full : finrank ℝ (Submodule.span ℝ (Set.range (augmented p)))=d+1)
    (cut : ∀ t, Δ.Missing t → t.card≤s+1) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f∈affine Δ p s,
      ∃ l : List V, l.length=s-1 ∧ partials l f=r} :=
  natural_affine_recovery generic_hr_step hs hd boundary full cut

/-- Equality of the actual middle affine stress spaces determines the
labeled vertex configuration up to an affine equivalence. -/
theorem full_natural_affine_reconstruction (hs : 2≤s) (hd : d=2*s)
    (a : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (b : Boundary Γ (Submodule.span ℝ (Set.range (augmented q))))
    (fp : finrank ℝ (Submodule.span ℝ (Set.range (augmented p)))=d+1)
    (fq : finrank ℝ (Submodule.span ℝ (Set.range (augmented q)))=d+1)
    (ha : ∀ t, Δ.Missing t → t.card≤s+1) (hb : ∀ t, Γ.Missing t → t.card≤s+1)
    (same : affine Δ p s=affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i)=q i :=
  natural_affine_reconstruction generic_hr_step hs hd a b fp fq ha hb same

#print axioms polytopal_hr_all
#print axioms full_natural_affine_recovery
#print axioms full_natural_affine_reconstruction
end KiwiLean.R420
