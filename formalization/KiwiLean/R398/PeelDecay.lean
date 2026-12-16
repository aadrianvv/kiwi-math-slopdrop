import KiwiLean.R398.PeelLayers

/-!
# Geometric decay from fixed-ratio layers

An upper bound p on one ring crossing is raised to the full number
of disjoint rings. This is a site-law statement, uniform span the
domain and span the choice of the chart coordinate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def Blocked (V : Set Site) (ρ : Site → ℝ) (a b p : ℝ) :=
  ∀ r : ℝ, a ≤ r → 8*r ≤ b → (siteLaw critical).real (bridge V ρ r) ≤ p

theorem layer_power {V : Set Site} {ρ : Site → ℝ} {a b e h p : ℝ}
    (fin : V.Finite) (lip : MeshBound V ρ e) (hp : 0 < h) (tiny : e ≤ h/2) (start : a ≤ h/2)
    (pp : 0 ≤ p) (block : Blocked V ρ h b p) (n : ℕ) (fits : 32^n*h ≤ b) :
    arm V ρ a b ⊆ layers V ρ h n ∧ (siteLaw critical).real (layers V ρ h n) ≤ p^n := by
  induction n generalizing h with
  | zero =>
    rw [layers,probReal_univ,pow_zero]
    exact ⟨subset_univ _,le_rfl⟩
  | succ n ih =>
    rw [pow_succ,mul_assoc] at fits
    have le : h ≤ 32*h := by linarith
    have span : 8*h ≤ b := by
      have m := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 32) (n := n)) (by positivity : 0 ≤ 32*h)
      linarith only [m,fits,hp]
    obtain ⟨sub,bd⟩ := ih (h := 32*h) (by positivity) (by linarith) (by linarith)
      (fun r hr => block r (le.trans hr)) fits
    rw [layers,pow_succ]
    refine ⟨subset_inter sub (arm_bridge lip hp tiny start span),?_⟩
    rw [bridge_fresh fin (layers_measurable fin n) (layers_fresh hp le_rfl n)]
    exact mul_le_mul bd (block h le_rfl span) measureReal_nonneg (pow_nonneg pp _)

theorem arm_geometric {V : Set Site} {ρ : Site → ℝ} {a b e h p : ℝ}
    (fin : V.Finite) (lip : MeshBound V ρ e) (hp : 0 < h) (tiny : e ≤ h/2) (start : a ≤ h/2)
    (pp : 0 ≤ p) (block : Blocked V ρ h b p) (n : ℕ) (fits : 32^n*h ≤ b) :
    (siteLaw critical).real (arm V ρ a b) ≤ p^n := by
  obtain ⟨sub,bd⟩ := layer_power fin lip hp tiny start pp block n fits
  exact (measureReal_mono sub).trans bd

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
