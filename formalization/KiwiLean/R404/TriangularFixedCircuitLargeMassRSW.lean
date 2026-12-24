
import KiwiLean.R404.TriangularReservoirGridRSWScale
import KiwiLean.R404.TriangularFixedCircuitLargeGridChoice

/-! Plug literal RSW rectangles into the m-first fixed-circuit
large-mass lemma. Only the local one-arm moment inputs are
retained at this interface. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem exists_fixedInterior_large_mass_of_armWindow
    {K k Λ Kmulti Bscale A : ℝ} (hK : 0≤K) (hk : 0<k)
    (Λ0 : 0≤Λ) (K1 : 1≤Kmulti) (B0 : 0<Bscale) (A0 : 0<A) (B : ℝ) :
    ∃ (m : ℕ) (c R₀ : ℝ), 0<c ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊Bscale*R⌋₊ Kmulti) →
      ∀ l ≥ 4000*(m+1), (l:ℝ)≤A*R → ∀ (C : AnnularCandidate 0 l) {seed : Site}, seed∈C.boundary →
      ∀ (z : Site), 0∉boxAround z l →
      let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
      (∀ (x : Site) (L : ℕ), 0<L → L≤3*t →
        (siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent)) →
      (∀ x : Site, k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t))) →
      c ≤ (siteLaw p).real {ω | B*(l:ℝ)^volumeExponent ≤ (C.fixedInteriorCount seed ω:ℝ)} := by
  obtain ⟨m,Hm⟩ := exists_fixedInterior_large_mass_choose_grid_first hK hk B
  obtain ⟨cCross,R₀,hcCross,hR₀,Hgrid⟩ := exists_fixedGridOrdinary_of_armWindow m Λ0 K1 B0 A0
  obtain ⟨c,hc,Hmass⟩ := Hm hcCross
  refine ⟨m,c,R₀,hc,hR₀,?_⟩
  intro R hR p near arms l hl lR C seed hs z h0 t hUpper hLower
  have E := Hgrid hR near arms l hl lR C z h0
  exact Hmass l hl C hs p z h0 hUpper hLower E.circuit
    (gridStartSites m z t l) (gridBridgeSites z t) E.bridgeInside E.start E.link

#print axioms exists_fixedInterior_large_mass_of_armWindow

end
end KiwiLean.R404.Triangular.RectPivotal

