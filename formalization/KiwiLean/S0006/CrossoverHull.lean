import KiwiLean.S0006.CrossoverClip
import Mathlib.Analysis.Convex.Hull

/-! The clipped profile is precisely the convex hull, not merely a
convenient convex superseding body. -/
namespace KiwiLean.S0006
open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem crossClip_eq_convexHull (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    crossClipProduct F α = convexHull ℝ (crossOriginalProduct F α) := by
  have hα : 0<α := by linarith
  apply Subset.antisymm
  · rintro ⟨z,y⟩ hp
    by_cases hz : crossWaistEdge α≤|z|
    · apply subset_convexHull ℝ _
      change ‖y‖^2≤crossRadiusSq α z
      have hh : ‖y‖^2≤crossClipRadiusSq α z := hp
      rwa [crossClip_eq_outside α z ha ha1 hz] at hh
    · have hp' : ‖y‖^2≤crossMaxSq α := (show ‖y‖^2≤crossClipRadiusSq α z from hp).trans
        (crossClipRadiusSq_le_max α z hα ha1)
      let t := crossWaistEdge α
      have ht : 0<t := crossWaistEdge_pos α ha ha1
      have h₁ : (t,y)∈crossOriginalProduct F α := by
        change ‖y‖^2≤crossRadiusSq α t
        rw [crossover_max_attained α ha ha1]
        exact hp'
      have h₂ : (-t,y)∈crossOriginalProduct F α := by
        change ‖y‖^2≤crossRadiusSq α (-t)
        change ‖y‖^2≤crossRadiusSq α t at h₁
        have heq : crossRadiusSq α (-t)=crossRadiusSq α t := by
          unfold crossRadiusSq
          rw [neg_sq,show (-t)^4=t^4 by ring]
        rw [heq]
        exact h₁
      have hz' : |z|≤t := (lt_of_not_ge hz).le
      let a := (t+z)/(2*t)
      let b := (t-z)/(2*t)
      have ha' : 0≤a := by dsimp [a]; exact div_nonneg (by linarith [(abs_le.mp hz').1]) (by positivity)
      have hb' : 0≤b := by dsimp [b]; exact div_nonneg (by linarith [(abs_le.mp hz').2]) (by positivity)
      have hab : a+b=1 := by dsimp [a,b]; field_simp [ht.ne']; ring
      have hc := (convex_convexHull ℝ (crossOriginalProduct F α))
        (subset_convexHull ℝ _ h₁) (subset_convexHull ℝ _ h₂) ha' hb' hab
      have heq : a • (t,y)+b • (-t,y)=(z,y) := by
        ext
        · change a*t+b*(-t)=z
          dsimp [a,b]; field_simp [ht.ne']; ring
        · change a • y+b • y=y
          rw [←add_smul,hab,one_smul]
      rwa [heq] at hc
  · exact convexHull_min (crossOriginal_subset_clip α hα ha1) (crossClip_convex α hα ha1)

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossClip_eq_convexHull
