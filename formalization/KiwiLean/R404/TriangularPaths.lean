import KiwiLean.R404.TriangularShell
import Mathlib.Data.Fin.Tuple.Basic

/-! R404: finite walks in the actual triangular lattice. The walk
presentation is equivalent to the original finite path definition. The
first-hit lemma makes a radius-layer test a finite-box event. -/

noncomputable section

open Set Relation
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

theorem adjacent_symm {x y : Site} (h : adjacent x y) : adjacent y x := by
  rcases h with h | h | h
  · exact Or.inl ⟨by simpa only [abs_sub_comm] using h.1, h.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.1.symm, by simpa only [abs_sub_comm] using h.2⟩)
  · exact Or.inr (Or.inr ⟨h.1.symm, by simpa only [abs_sub_comm] using h.2⟩)

theorem siteRadius_zero : siteRadius (0 : Site) = 0 := rfl

theorem adjacent_siteRadius_le {x y : Site} (h : adjacent x y) :
    siteRadius y ≤ siteRadius x + 1 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (|c - a| = 1 ∧ d = b) ∨ (c = a ∧ |d - b| = 1) ∨
    (c + d = a + b ∧ |c - a| = 1) at h
  change max c.natAbs d.natAbs ≤ max a.natAbs b.natAbs + 1
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨ha,hb⟩ := abs_le.mp h₁.le
    omega
  · obtain ⟨ha,hb⟩ := abs_le.mp h₂.le
    omega
  · obtain ⟨ha,hb⟩ := abs_le.mp h₂.le
    omega

/-- All vertices, including both endpoints, must belong to U.
For percolation U will be the open sites in an allowed region. -/
def Walk (U : Set Site) (x y : Site) : Prop :=
  x ∈ U ∧ ReflTransGen (fun u v => adjacent u v ∧ v ∈ U) x y

namespace Walk

theorem refl {U : Set Site} {x : Site} (h : x ∈ U) : Walk U x x :=
  ⟨h, .refl⟩

theorem tail {U : Set Site} {x y z : Site} (h : Walk U x y)
    (e : adjacent y z) (hz : z ∈ U) : Walk U x z :=
  ⟨h.1, h.2.tail ⟨e,hz⟩⟩

theorem target_mem {U : Set Site} {x y : Site} (h : Walk U x y) : y ∈ U := by
  rcases h.2 with _ | ⟨_,he⟩
  · exact h.1
  · exact he.2

theorem trans {U : Set Site} {x y z : Site} (h : Walk U x y)
    (h' : Walk U y z) : Walk U x z := ⟨h.1, h.2.trans h'.2⟩

theorem mono {U V : Set Site} (hUV : U ⊆ V) {x y : Site}
    (h : Walk U x y) : Walk V x y :=
  ⟨hUV h.1, ReflTransGen.mono (fun _ _ he => ⟨he.1,hUV he.2⟩) x y h.2⟩

/-- Shrink the available graph whenever the entire reachable component
of the start is in the smaller region. -/
theorem restrict_of_component {U V : Set Site} {x y : Site} (h : Walk U x y)
    (hV : ∀ z, Walk U x z → z ∈ V) : Walk (U ∩ V) x y := by
  obtain ⟨hx,hw⟩ := h
  induction hw with
  | refl => exact refl ⟨hx,hV x (refl hx)⟩
  | tail hprev he ih =>
    exact ih.tail he.1 ⟨he.2,hV _ ⟨hx,hprev.tail he⟩⟩

theorem of_path {U : Set Site} {n : ℕ} (u : Fin (n+1) → Site)
    (he : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    (hu : ∀ i, u i ∈ U) : Walk U (u 0) (u (Fin.last n)) := by
  have h (i : Fin (n+1)) : Walk U (u 0) (u i) :=
    Fin.induction (refl (hu 0)) (fun i ih => ih.tail (he i) (hu i.succ)) i
  exact h _

theorem exists_path {U : Set Site} {x y : Site} (h : Walk U x y) :
    ∃ (n : ℕ) (u : Fin (n+1) → Site), u 0 = x ∧ u (Fin.last n) = y ∧
      (∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)) ∧ ∀ i, u i ∈ U := by
  obtain ⟨hx,hw⟩ := h
  induction hw with
  | refl =>
    exact ⟨0,fun _ => x,rfl,rfl,fun i => Fin.elim0 i,fun _ => hx⟩
  | @tail y z _ he ih =>
    obtain ⟨n,u,hu₁,hu₂,hu₃,hu₄⟩ := ih
    refine ⟨n+1,Fin.snoc u z,?_,?_,?_,?_⟩
    · simpa only [Fin.snoc_apply_zero] using hu₁
    · simp only [Fin.snoc_last]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.succ_last, hu₂] using he.1
      · simpa [← Fin.castSucc_succ] using hu₃ j
    · exact Fin.lastCases (by simpa using he.2) (fun j => by simpa using hu₄ j)

/-- An open walk from zero that leaves the strict box must first hit its
integer boundary, with the entire prefix in the closed box. -/
theorem prefix_layer {U : Set Site} {r : ℕ} (hr : 0 < r) {x : Site}
    (h : Walk U 0 x) :
    (siteRadius x < r ∧ Walk (U ∩ {y | siteRadius y < r}) 0 x) ∨
      ∃ y, siteRadius y = r ∧ Walk (U ∩ {z | siteRadius z ≤ r}) 0 y := by
  obtain ⟨h₀,hw⟩ := h
  induction hw with
  | refl =>
    have hlt : siteRadius (0 : Site) < r := siteRadius_zero ▸ hr
    exact Or.inl ⟨hlt, refl ⟨h₀,hlt⟩⟩
  | @tail y z _ he ih =>
    rcases ih with ⟨hy,hw⟩ | hearlier
    · by_cases hz : siteRadius z < r
      · exact Or.inl ⟨hz,hw.tail he.1 ⟨he.2,hz⟩⟩
      · have hb := adjacent_siteRadius_le he.1
        have hzr : siteRadius z = r := by omega
        have hw' : Walk (U ∩ {v | siteRadius v ≤ r}) 0 y :=
          hw.mono (show U ∩ {v | siteRadius v < r} ⊆ U ∩ {v | siteRadius v ≤ r} by
            intro v hv
            exact ⟨hv.1,Nat.le_of_lt hv.2⟩)
        exact Or.inr ⟨z,hzr,hw'.tail he.1 ⟨he.2,hzr.le⟩⟩
    · exact Or.inr hearlier

end Walk

def openSites (ω : Config) : Set Site := {x | ω x = true}

theorem mem_originCluster_iff_walk {ω : Config} {x : Site} :
    x ∈ originCluster ω ↔ Walk (openSites ω) 0 x := by
  constructor
  · rintro ⟨n,u,hu⟩
    simpa only [u.property.1,u.property.2.1] using Walk.of_path u.val u.property.2.2 hu
  · intro h
    obtain ⟨n,u,h₁,h₂,he,hu⟩ := h.exists_path
    exact ⟨n,⟨u,h₁,h₂,he⟩,hu⟩

/-- Layer hit for any prescribed set of allowed open sites. -/
def HitsLayer (U : Set Site) (r : ℕ) : Prop :=
  ∃ x, siteRadius x = r ∧ Walk (U ∩ {y | siteRadius y ≤ r}) 0 x

theorem le_clusterRadius_iff_hitsLayer {ω : Config} {r : ℕ} (hr : 0 < r) :
    (r : ℝ≥0∞) ≤ clusterRadius ω ↔ HitsLayer (openSites ω) r := by
  constructor
  · intro h
    by_contra hn
    have hu : ∀ x ∈ originCluster ω, siteRadius x ≤ r-1 := by
      intro x hx
      rcases (mem_originCluster_iff_walk.mp hx).prefix_layer hr with ⟨hxa,_⟩ | hh
      · omega
      · exact (hn hh).elim
    have hbound : clusterRadius ω ≤ ((r-1 : ℕ) : ℝ≥0∞) := by
      unfold clusterRadius
      apply iSup_le
      intro x
      by_cases hx : x ∈ originCluster ω
      · simpa [hx] using
          (show (siteRadius x : ℝ≥0∞) ≤ ((r-1 : ℕ) : ℝ≥0∞) by exact_mod_cast hu x hx)
      · simp [hx]
    have hn' : r ≤ r-1 := by exact_mod_cast h.trans hbound
    omega
  · rintro ⟨x,hx,hw⟩
    rw [← hx]
    exact siteRadius_le_clusterRadius (mem_originCluster_iff_walk.mpr (hw.mono inter_subset_left))

#print axioms adjacent_siteRadius_le
#print axioms mem_originCluster_iff_walk
#print axioms le_clusterRadius_iff_hitsLayer

end KiwiLean.R404.Triangular
