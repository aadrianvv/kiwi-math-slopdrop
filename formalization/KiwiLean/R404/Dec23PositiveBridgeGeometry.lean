import KiwiLean.R404.TriangularOrdinaryShieldRoot
import KiwiLean.R404.TriangularRectRSWGlue
import Mathlib.Tactic

/-! Literal core bridges of §8 from genuine rectangular crossings.
A narrow rectangle starts and ends at the actual core center lines,
with all paths inside the prescribed test support. -/
namespace KiwiLean.R404.Triangular
open Set Finset MeasureTheory Real RectPivotal
open scoped ENNReal Classical Topology BigOperators
noncomputable section

private theorem core_rect_left {l : ℕ} (a : ℤ) {z : Site}
    (hz : z∈axisRectangle (a*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)))
    (hx : z.1=a*(l:ℤ)) : z∈boxAround (a*(l:ℤ),0) (l/4) := by
  obtain ⟨⟨_,_⟩,⟨hy₁,hy₂⟩⟩:=hz
  have hy : |z.2|≤((l/4:ℕ):ℤ) := by
    push_cast at hy₂; exact abs_le.mpr ⟨hy₁,by linarith⟩
  change max (z.1-a*(l:ℤ)).natAbs (z.2-0).natAbs≤l/4
  rw [hx,sub_self,Int.natAbs_zero,sub_zero,zero_max,← Int.natCast_natAbs] at *
  exact_mod_cast hy

private theorem core_rect_right {l : ℕ} (a : ℤ) {z : Site}
    (hz : z∈axisRectangle (a*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)))
    (hx : z.1=a*(l:ℤ)+((8*l:ℕ):ℤ)) : z∈boxAround ((a+8)*(l:ℤ),0) (l/4) := by
  obtain ⟨⟨_,_⟩,⟨hy₁,hy₂⟩⟩:=hz
  have hy : |z.2|≤((l/4:ℕ):ℤ) := by
    push_cast at hy₂; exact abs_le.mpr ⟨hy₁,by linarith⟩
  have he : z.1=(a+8)*(l:ℤ) := by push_cast at hx; linarith [hx]
  change max (z.1-(a+8)*(l:ℤ)).natAbs (z.2-0).natAbs≤l/4
  rw [he,sub_self,Int.natAbs_zero,sub_zero,zero_max,← Int.natCast_natAbs] at *
  exact_mod_cast hy

private theorem core_rect_inside (l : ℕ) (a : ℤ) :
    axisRectangle (a*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)) ⊆ shieldWindow l (a-2) (a+10) (-2) 2 := by
  rintro z ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
  have hl : 0≤(l:ℤ) := by positivity
  have hd : ((l/4:ℕ):ℤ)≤(l:ℤ) := by exact_mod_cast Nat.div_le_self l 4
  push_cast at hx₂ hy₂
  exact ⟨by linarith only [hx₁,hl],by linarith only [hx₂,hl],
    by linarith only [hy₁,hd,hl],by linarith only [hy₂,hd,hl]⟩

private theorem bridge_sites_eq (l : ℕ) (i : ShieldOpenIndex) :
    (↑(literalShieldBridgeTest l i).sites : Set Site)=shieldOpenWindow l i := Set.Finite.coe_toFinset _

private theorem root_bridge_sites_eq (l : ℕ) :
    (↑(literalRootBridgeTest l).sites : Set Site)=shieldRootWindow l := Set.Finite.coe_toFinset _

theorem core_rect_shieldBridge_subset (l : ℕ) (i : ShieldOpenIndex) (hi : i.1≠0) :
    horizontalRect (8*i.2*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)) ⊆ (literalShieldBridgeTest l i).event := by
  rintro ω ⟨x,y,hx,hy,hwalk⟩
  have hboxX := core_rect_left (8*i.2) hwalk.source_mem.2 hx
  have hboxY := core_rect_right (8*i.2) hwalk.target_mem.2 hy
  have hYeq : (8*i.2+8)*(l:ℤ)=8*(i.2+1)*(l:ℤ) := by ring
  refine ⟨x,hboxX,y,?_,?_⟩
  · rwa [hYeq] at hboxY
  · have H := hwalk.mono (show openSites ω ∩ axisRectangle _ _ _ _ ⊆ openSites ω ∩ shieldOpenWindow l i from by
      intro z hz; refine ⟨hz.1,?_⟩; rw [shieldOpenWindow,ite_eq_right hi]; exact core_rect_inside l (8*i.2) hz.2)
    rw [← bridge_sites_eq l i] at H
    exact H

theorem core_rect_rootBridge_subset (l : ℕ) :
    horizontalRect 0 (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)) ⊆ (literalRootBridgeTest l).event := by
  rintro ω ⟨x,y,hx,hy,hwalk⟩
  have hwalk' : Walk (openSites ω∩axisRectangle (0*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4))) x y := by simpa using hwalk
  have hboxX := core_rect_left (0:ℤ) hwalk'.source_mem.2 (by simpa using hx)
  have hboxY := core_rect_right (0:ℤ) hwalk'.target_mem.2 (by simpa using hy)
  refine ⟨x,by simpa using hboxX,y,by simpa [shieldCenter] using hboxY,?_⟩
  have H := hwalk'.mono (show openSites ω∩axisRectangle _ _ _ _ ⊆ openSites ω∩shieldRootWindow l from by
    intro z hz; refine ⟨hz.1,?_⟩; simpa [shieldRootWindow] using core_rect_inside l 0 hz.2)
  rw [← root_bridge_sites_eq l] at H
  exact H

/-- The uniform bridge probability, simultaneously for arbitrary label i
and the distinguished root bridge. No conditioning on circuits. -/
theorem StripWindow.literal_bridges {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m l J : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (hl : 20≤l) (hJ : 100≤J) (room : 22*l≤J*m) :
    (∀ i : ShieldOpenIndex, i.1≠0 → q^(2*J+1)≤(siteLaw p).real (literalShieldBridgeTest l i).event) ∧
      q^(2*J+1)≤(siteLaw p).real (literalRootBridgeTest l).event := by
  have aspect : 8*l≤J*(2*(l/4)) := by
    have H₀ : 8*l≤100*(2*(l/4)) := by omega
    exact H₀.trans (Nat.mul_le_mul_right _ hJ)
  have rr : 8*l≤J*m := (by omega : 8*l≤22*l).trans room
  constructor
  · intro i hi
    exact (H.horizontal hm (8*i.2*(l:ℤ)) (-((l/4:ℕ):ℤ)) (by omega) (by omega) aspect rr).trans
      (measureReal_mono (core_rect_shieldBridge_subset l i hi))
  · exact (H.horizontal hm 0 (-((l/4:ℕ):ℤ)) (by omega) (by omega) aspect rr).trans
      (measureReal_mono (core_rect_rootBridge_subset l))

#print axioms core_rect_shieldBridge_subset
#print axioms core_rect_rootBridge_subset
#print axioms StripWindow.literal_bridges
end KiwiLean.R404.Triangular
