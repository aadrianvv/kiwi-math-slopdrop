module

public import KiwiLean.R420.Tilt

public section

/-! # The obstruction for an actual separating height

We use a basis of the restricted angular rows as the parameter system
of the odd-dimensional zero section. By tilting a supporting row, this
section is again a centered simplicial polytope.
-/
noncomputable section
namespace KiwiLean.R420.Section
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

universe u

variable {V : Type u} {W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {Δ : Complex V} {d e k : ℕ} {θ : Fin d → V → ℝ} {φ : Fin e → W → ℝ}
    {h : V → ℝ} {ι : W ↪ V}

local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))
local notation "H" => Submodule.span ℝ (Set.range θ)

omit [Fintype V] [DecidableEq V] [Fintype W] in
theorem Rows.affine (m : Rows ι θ φ) :
    (B).map (LinearMap.funLeft ℝ ℝ ι) = Submodule.span ℝ (Set.range (prepend 1 φ)) := by
  rw [affineRows,affineRows,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
  rw [← show _ = Submodule.span ℝ (Set.range φ) from m]
  rfl

variable (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
    (sep : Separates (adjacent Δ) h) (hh : h ∈ Submodule.span ℝ (Set.range θ))

include sep hh

variable (G : PolyGraph (Submodule.span ℝ (Set.range (prepend 1 θ))) (adjacent Δ))
    (zero : ∀ i, i ∈ Set.range ι ↔ h i = 0)
include G zero

omit [Fintype W] in
include z in
theorem centered (m : Rows ι θ φ) : Centered φ := by
  intro b hb nonneg
  rw [← show _ = Submodule.span ℝ (Set.range φ) from m] at hb
  obtain ⟨f,hf,rfl⟩ := hb
  have pos (v : V) (hv : h v = 0) : 0 ≤ f v := by
    obtain ⟨w,rfl⟩ := (zero _).mpr hv
    exact nonneg w
  obtain ⟨c,le⟩ := tilt G sep (angular_le θ hh) (angular_le θ hf) pos
  have eq := z _ (Submodule.add_mem _ hf (Submodule.smul_mem _ c hh)) le
  funext i
  have eqi := congrFun eq (ι i)
  rwa [Pi.add_apply,Pi.smul_apply,(zero _).mp (Set.mem_range_self _),smul_zero,add_zero] at eqi

include p z full in
omit [Fintype W] in
theorem frame (dim : e+1 = d) : ∃ φ : Fin e → W → ℝ,
    Rows ι θ φ ∧ Boundary (induced Δ ι) (Submodule.span ℝ (Set.range (prepend 1 φ))) ∧
    Centered φ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1 := by
  let M := (H).map (LinearMap.funLeft ℝ ℝ ι)
  have size : finrank ℝ M = e := by
    have r := dimension G sep zero (angular_le θ) hh
    rw [Section.dim full] at r
    exact Nat.add_right_cancel (r.trans dim.symm)
  let t := finBasisOfFinrankEq ℝ M size
  let φ : Fin e → W → ℝ := fun i => (t i).val
  have m : Rows ι θ φ := by
    have eq := congrArg (Submodule.map M.subtype) t.span_eq
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at eq
    exact eq.symm
  have fac := boundary (angular_le θ hh) zero G sep p
  have r := dimension G sep zero le_rfl (angular_le θ hh)
  rw [m.affine] at r fac
  rw [full] at r
  exact ⟨φ,m,fac,centered z sep hh G zero m,(Nat.add_right_cancel r).trans dim.symm⟩

omit G zero

include p z full in
theorem exclude_crease (cut : Bounded Δ (k+3)) (hd : d = k+2+(k+2))
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (soc : Socle (linear Δ θ) d tr)
    (odd : ∀ (W : Type u) [Fintype W] [DecidableEq W] (Λ : Complex W)
      (φ : Fin (d-1) → W → ℝ), Boundary Λ (Submodule.span ℝ (Set.range (prepend 1 φ))) →
        Centered φ → finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = d-1+1 →
          ∃ τ, Socle (linear Λ φ) (d-1) τ)
    {l : Canonical.Ring Δ θ} (hl : l ∈ linear Δ θ)
    (reg : Regular (linear Δ θ ^ (k+1)) (l^2)) (links : Natural.Links Δ θ k l) :
    ¬ Invisible (linear Δ θ) (k+1) l (Canonical.project Δ θ (form fun j => max (h j) 0)) := by
  classical
  let G := p.graph (by omega) (one_mem θ)
  let i := Function.Embedding.subtype (fun v => h v = 0)
  have zero (v) : v ∈ Set.range i ↔ h v = 0 := by
    constructor
    · rintro ⟨w,rfl⟩; exact w.property
    exact fun hv => ⟨⟨_,hv⟩,rfl⟩
  have eq : d-1+1 = d := by omega
  obtain ⟨φ,m,q,w,r⟩ := frame p z full sep hh G zero eq
  obtain ⟨τ,top⟩ := odd _ _ _ q w r
  exact exclude G (angular_le θ) sep hh zero m (Section.interpolate p z)
    (Section.interpolate q w) cut hd eq soc top hl reg links

#print axioms exclude_crease
end KiwiLean.R420.Section
