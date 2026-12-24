module

public import KiwiLean.R420.FigureInduction

/-! # A single primitive degree suffices for natural reconstruction

Only the form (−1)^i deg(ℓ a²) on ker(ℓ²) of a centered (2i+1)-polytope
is required. Here i = s−1 for a reconstruction in dimension 2s. -/
public section
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Origin
set_option autoImplicit false
universe u

@[expose] def OddSign (i : ℕ) :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (Λ : Complex W)
    (φ : Fin (i+i+1) → W → ℝ),
    Boundary Λ (Submodule.span ℝ (Set.range (prepend 1 φ))) → Centered φ →
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = i+i+1+1 →
    PrimitiveSign Λ φ i 1

theorem injectivity_of_odd_sign {d k : ℕ} (size : d = k+2+(k+2))
    (hr : OddSign.{u} (k+1)) : InjectivityIn.{u} d k := by
  classical
  intro V _ _ Δ θ p z full
  have dim : k+1+(k+1)+1+1 = d := by omega
  constructor
  · apply regular_of_sign p z full (i:=k+1) (r:=1) dim
    intro tr t v
    obtain ⟨φ,f,b,c,r,h,eq⟩ := Figure.local_data p z full (by omega) dim v
    exact vertex_sign p z full t dim b c r h eq rfl (hr _ _ _ b c r)
  intro v a ha zero
  obtain ⟨φ,f,b,c,r,h,eq⟩ := Figure.local_data p z full (by omega) dim v
  obtain ⟨tr,soc⟩ := polytope_socle p z full
  obtain ⟨τ,top⟩ := PositiveTrace.exists_trace b c r
  have soc' := Eq.mp (congrArg (fun n => Socle (linear Δ θ) n tr) dim.symm) soc
  have q : f (descend Δ θ 1 * a) = 0 := h.inj soc' top.1 (i:=k+1+1) (by omega)
    (Natural.up (Section.form_linear _) ha) (by rw [mul_left_comm]; exact zero)
  rw [map_mul,eq] at q
  apply h.ker
  by_contra nz
  have pos := hr _ _ _ b c r _ top _ (h.project ha) (by rw [pow_succ',pow_one,mul_assoc,q,mul_zero]) nz
  rw [pow_one,q,zero_mul,map_zero,mul_zero] at pos
  exact lt_irrefl _ pos

variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : Complex V} {p q : V → Fin d → ℝ}
    (hr : OddSign.{u} (s-1)) (hs : 2 ≤ s) (hd : d = 2*s)
include hr hs hd

theorem recovery_of_odd_sign
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (full : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (cut : ∀ t, Δ.Missing t → t.card ≤ s+1) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f ∈ affine Δ p s,
      ∃ l : List V, l.length = s-1 ∧ partials l f = r} := by
  rw [show s-1 = s-2+1 by omega] at hr
  exact recovery_of_injectivity (injectivity_of_odd_sign (by omega) hr) hs hd boundary full cut

theorem reconstruction_of_odd_sign
    (a : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (b : Boundary Γ (Submodule.span ℝ (Set.range (augmented q))))
    (fp : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (fq : finrank ℝ (Submodule.span ℝ (Set.range (augmented q))) = d+1)
    (ha : ∀ t, Δ.Missing t → t.card ≤ s+1) (hb : ∀ t, Γ.Missing t → t.card ≤ s+1)
    (same : affine Δ p s = affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i) = q i := by
  apply equiv_of_affine (Δ:=Δ) (Γ:=Γ)
  rw [recovery_of_odd_sign hr hs hd a fp ha,recovery_of_odd_sign hr hs hd b fq hb,same]

#print axioms recovery_of_odd_sign
#print axioms reconstruction_of_odd_sign
end KiwiLean.R420
