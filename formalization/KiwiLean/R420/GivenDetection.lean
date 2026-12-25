module

public import KiwiLean.R420.BalancePoint

/-! # Detection for the given coordinates from centered face-ring inputs

A positive choice of origin gives a neighborhood of multiplication
charts. If an extra invisible row exists, their compatibility forces a
separating height. Centering again on that hyperplane contradicts the
odd-section obstruction. No genericity or rationality is assumed. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Filter Topology
set_option autoImplicit false
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {d k : ℕ} {Δ : Complex V}
    {p : Fin d → V → ℝ}
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 p))
local notation "L" => rows Δ p (k+1)

theorem no_extra (boundary : Boundary Δ B) (full : finrank ℝ B = d+1)
    (cut : Bounded Δ (k+3)) (hd : d = k+2+(k+2))
    (even : ∀ a, Centered (translate p a) → Inputs Δ (translate p a) k)
    (odd : ∀ (W : Type u) [Fintype W] [DecidableEq W] (Λ : Complex W)
      (φ : Fin (d-1) → W → ℝ), Boundary Λ (Submodule.span ℝ (Set.range (prepend 1 φ))) →
        Centered φ → finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = d-1+1 →
          ∃ τ, Socle (linear Λ φ) (d-1) τ) :
    L ≤ B := by
  by_contra extra
  obtain ⟨_,_,_,⟨v,_⟩,_⟩ := (boundary ∅).mp Δ.empty
  have : Nonempty V := ⟨v⟩
  have bd (a : Fin d → ℝ) :
      Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 (translate p a)))) := by
    rw [translate_span]
    exact boundary
  obtain ⟨f,pos,one,_⟩ := weight v 0 le_rfl
  have near : ∀ᶠ u in 𝓝 (fun i => f (p i)), Nonempty (Chart (product Δ) p L u) :=
    (near_center p full pos one).mono fun u z =>
      chart p u (Section.interpolate (bd u) z) cut hd (even u z)
  have G := boundary.graph (by omega) (Section.one_mem p)
  obtain ⟨h,hh,sep,hL⟩ :=
    crease_of_charts p (product Δ) G (affine_le _ _ _) extra (symm Δ) edge near
  obtain ⟨g,gp,unit,hg⟩ := balance_point sep.pos sep.neg
  let a := fun i => g (p i)
  have z : Centered (translate p a) := center p gp unit (fun _ => rfl)
  have dim : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 (translate p a)))) = d+1 := by
    rw [translate_span,full]
  have data := even a z
  obtain ⟨tr,soc⟩ := data.socle
  rw [← same_rows Δ p (translate_span p a)] at hL
  exact Section.exclude_crease (bd a) z dim sep (angular_of_zero p hh unit hg)
    cut hd soc odd (Section.form_linear _) data.regular data.links hL.2

omit [DecidableEq V] in
theorem detects (bound : L ≤ B) : Detects (Δ.reduced (prepend 1 p)) (k+1) := by
  intro x hx h
  obtain ⟨a,rfl⟩ := form_exists hx
  exact (form_mem_iff _).mpr (bound ((in_rows Δ p _ _).mpr h))

#print axioms no_extra
#print axioms detects
end KiwiLean.R420.Origin
