import KiwiLean.R420.NongenericHR
import KiwiLean.R420.FigureInduction
import KiwiLean.R420.Given

/-! Simultaneous induction from actual generic chamber HR to arbitrary
centered simplicial coordinates, followed by both ranked natural affine
recovery and reconstruction conclusions. The sole remaining input to this
wrapper is the genuine generic chamber theorem in each dimension. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Origin
set_option autoImplicit false
universe u

def GenericHRIn (d : ℕ) :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (Δ : Complex V) (θ : Fin d → V→ℝ), GenericRealization Δ θ → HodgeRiemann Δ θ

theorem hr_induction_from_generic_steps
    (step : ∀ e, 1≤e → HRIn.{u} e → GenericHRIn.{u} (e+1)) :
    ∀ d, HRIn.{u} d := by
  intro d
  induction d with
  | zero =>
    intro V _ _ Δ θ p z full
    exact hr_small p z full (by omega)
  | succ e ih =>
    intro V _ _ Δ θ p z full
    by_cases small : e=0
    · subst e
      exact hr_small p z full (by omega)
    have he : 1≤e := by omega
    obtain ⟨b,_,_,⟨v,hv⟩,_⟩ := (p _).mp Δ.empty
    let _ : Nonempty V := ⟨v⟩
    have ip := Section.interpolate p z
    have rank := Section.dim full
    obtain ⟨samples⟩ := Facet.samples ip rank
    obtain ⟨S⟩ := samples.shell p z rank
    have hard : HardLefschetz Δ θ := by
      by_cases low : e+1≤2
      · exact hard_small p z full low
      · exact Figure.hard p z full (by omega) rfl ih
    exact hr_from_generic Δ θ (by omega) p z full S ip hard
      (fun φ h => step e he ih V Δ φ h)

theorem natural_duality (d : ℕ) : DualityIn.{u} d := by
  intro V _ _ Δ θ p z full
  exact polytope_socle p z full

variable (step : ∀ e, 1≤e → HRIn.{u} e → GenericHRIn.{u} (e+1))
variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : Complex V} {p q : V → Fin d → ℝ}

include step

theorem natural_affine_recovery (hs : 2≤s) (hd : d=2*s)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (full : finrank ℝ (Submodule.span ℝ (Set.range (augmented p)))=d+1)
    (cut : ∀ t, Δ.Missing t → t.card≤s+1) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f∈affine Δ p s,
      ∃ l : List V, l.length=s-1 ∧ partials l f=r} :=
  given_recovery (natural_duality d) (natural_duality (d-1))
    (injectivity_of_hr (k:=s-2) (by omega) (hr_induction_from_generic_steps step (d-1)))
    hs hd boundary full cut

theorem natural_affine_reconstruction (hs : 2≤s) (hd : d=2*s)
    (a : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (b : Boundary Γ (Submodule.span ℝ (Set.range (augmented q))))
    (fp : finrank ℝ (Submodule.span ℝ (Set.range (augmented p)))=d+1)
    (fq : finrank ℝ (Submodule.span ℝ (Set.range (augmented q)))=d+1)
    (ha : ∀ t, Δ.Missing t → t.card≤s+1) (hb : ∀ t, Γ.Missing t → t.card≤s+1)
    (same : affine Δ p s=affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i)=q i :=
  given_reconstruction (natural_duality d) (natural_duality (d-1))
    (injectivity_of_hr (k:=s-2) (by omega) (hr_induction_from_generic_steps step (d-1)))
    hs hd a b fp fq ha hb same

#print axioms hr_induction_from_generic_steps
#print axioms natural_affine_recovery
#print axioms natural_affine_reconstruction
end KiwiLean.R420.Wall
