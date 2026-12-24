import KiwiLean.R398.PeelSegment

/-!
# Localizing a long white path to geometric layers

Only the sites between radii h/2 and 9h are used to detect a
crossing from h to 8h. The slack allows arbitrary entrances to
and exits from the layer, provided adjacent radii differ by ≤ h/2.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

def band (V : Set Site) (ρ : Site → ℝ) (h : ℝ) : Set Site :=
  {z | z ∈ V ∧ ρ z ∈ Icc (h/2) (9*h)}

def bridge (V : Set Site) (ρ : Site → ℝ) (h : ℝ) : Set Config :=
  {ω | ∃ x y, ρ x ≤ h ∧ 8*h ≤ ρ y ∧ Walk (openSites ω ∩ band V ρ h) x y}

def arm (V : Set Site) (ρ : Site → ℝ) (a b : ℝ) : Set Config :=
  {ω | ∃ x y, ρ x ≤ a ∧ b ≤ ρ y ∧ Walk (openSites ω ∩ V) x y}

def MeshBound (V : Set Site) (ρ : Site → ℝ) (e : ℝ) :=
  ∀ x ∈ V, ∀ y ∈ V, adjacent x y → |ρ y - ρ x| ≤ e

theorem path_band {V : Set Site} {ρ : Site → ℝ} {e h : ℝ} {ω : Config} {x y : Site}
    (lip : MeshBound V ρ e) (hp : 0 < h) (tiny : e ≤ h/2)
    (walk : Walk (openSites ω ∩ V) x y) (start : ρ x ≤ h/2) :
    ω ∈ bridge V ρ h ∨ ρ y ≤ h/2 ∨ (ρ y < 8*h ∧
      ∃ s, ρ s ≤ h ∧ Walk (openSites ω ∩ band V ρ h) s y) := by
  obtain ⟨mem,path⟩ := walk
  induction path with
  | refl => exact Or.inr (Or.inl start)
  | @tail a b prev edge ih =>
    have inside := Walk.target_mem (show Walk (openSites ω ∩ V) x a from ⟨mem,prev⟩)
    have inc := (abs_le.mp (lip a inside.2 b edge.2.2 edge.1)).2
    rcases ih with ok|low|⟨mid,s,left,sub⟩
    · exact Or.inl ok
    · rcases le_total (ρ b) (h/2) with small|large
      · exact Or.inr (Or.inl small)
      · exact Or.inr (Or.inr ⟨by linarith,b,by linarith,
          Walk.refl ⟨edge.2.1,edge.2.2,large,by linarith⟩⟩)
    · rcases le_total (ρ b) (h/2) with small|large
      · exact Or.inr (Or.inl small)
      · have go : Walk (openSites ω ∩ band V ρ h) s b :=
          sub.tail edge.1 ⟨edge.2.1,edge.2.2,large,by linarith⟩
        rcases lt_or_ge (ρ b) (8*h) with lower|upper
        · exact Or.inr (Or.inr ⟨lower,s,left,go⟩)
        · exact Or.inl ⟨s,b,left,upper,go⟩

theorem arm_bridge {V : Set Site} {ρ : Site → ℝ} {a b e h : ℝ}
    (lip : MeshBound V ρ e) (hp : 0 < h) (tiny : e ≤ h/2) (start : a ≤ h/2)
    (stop : 8*h ≤ b) : arm V ρ a b ⊆ bridge V ρ h := by
  rintro ω ⟨x,y,s,t,path⟩
  rcases path_band lip hp tiny path (s.trans start) with good|small|mid
  · exact good
  · exfalso;linarith
  · exact (mid.1.not_ge (stop.trans t)).elim

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
