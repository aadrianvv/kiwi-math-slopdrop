import KiwiLean.R404.TriangularShortcutScaleTermination

/-! R404 SHORTCUTS §3: an ordered small displacement preserves
absence of bad revisits at slightly relaxed scales. Endpoint
far-ness is transported using the identical graph path endpoints. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404.Triangular

private theorem abs_dist_change_le {X : Type*} [PseudoMetricSpace X]
    {x x' y y' : X} {e : ℝ} (hx : dist x x' ≤ e) (hy : dist y y' ≤ e) :
    |dist x y-dist x' y'| ≤ 2*e := by
  have H := dist_triangle x x' y
  have H' := dist_triangle x' y' y
  have I := dist_triangle x' x y'
  have I' := dist_triangle x y y'
  rw [dist_comm y' y] at H'
  rw [dist_comm x' x] at I
  exact abs_le.mpr ⟨by linarith only [I,I',hx,hy],by linarith only [H,H',hx,hy]⟩

theorem no_equilateralShortcutViolation_of_orderedWithin {R δ δ' γ γ' a a' e : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hδ : δ'+2*e ≤ δ) (hg : γ+e ≤ γ')
    (hA : 16*a+2*e ≤ 16*a') (hEndMargin : δ'+e < γ')
    {x y : Site} (p q : latticeWalkGraph.Walk x y)
    (h : OrderedListWithin (q.support.map (scaledEquilateral R)) (p.support.map (scaledEquilateral R)) e)
    (hClean : ¬EquilateralShortcutViolation R δ γ a p) :
    ¬EquilateralShortcutViolation R δ' γ' a' q := by
  obtain ⟨f,h₁,h₂,h₃⟩ := h
  let P (i : ℕ) := scaledEquilateral R (p.getVert i)
  let Q (i : ℕ) := scaledEquilateral R (q.getVert i)
  have hBound (i : ℕ) (hi : i ≤ q.length) : f i ≤ p.length := by
    have H := h₁ i (show i < (q.support.map (scaledEquilateral R)).length by
      rw [List.length_map,q.length_support]; omega)
    rw [List.length_map,p.length_support] at H
    omega
  have hOrder (i j : ℕ) (hij : i ≤ j) (hj : j ≤ q.length) : f i ≤ f j :=
    h₂ i j hij (show j < (q.support.map (scaledEquilateral R)).length by
      rw [List.length_map,q.length_support]; omega)
  have hDist (i : ℕ) (hi : i ≤ q.length) : dist (Q i) (P (f i)) ≤ e := by
    have H := h₃ i (show i < (q.support.map (scaledEquilateral R)).length by
      rw [List.length_map,q.length_support]; omega)
    rwa [q.shortcutListPoint_map_support _ hi,p.shortcutListPoint_map_support _ (hBound i hi)] at H
  have hBoth (i j : ℕ) (hi : i ≤ q.length) (hj : j ≤ q.length) :
      |dist (Q i) (Q j)-dist (P (f i)) (P (f j))| ≤ 2*e :=
    abs_dist_change_le (hDist i hi) (hDist j hj)
  rintro ⟨k,l,m₁,m₂,hk,hkl,hl,hkm₁,hm₁l,hkm₂,hm₂l,hNear,hStart,hEnd,hFar⟩
  have hL₁ : k ≤ q.length := by omega
  have hL₂ : l ≤ q.length := hl.le
  have hD₁ : m₁ ≤ q.length := hm₁l.trans hL₂
  have hD₂ : m₂ ≤ q.length := hm₂l.trans hL₂
  have hStartEq : Q 0 = P 0 := by simp [Q,P]
  have hEndEq : Q q.length = P p.length := by simp [Q,P]
  change γ' ≤ dist (Q k) (Q 0) at hStart
  change γ' ≤ dist (Q k) (Q q.length) at hEnd
  rw [hStartEq] at hStart
  rw [hEndEq] at hEnd
  have hStart' : γ ≤ dist (P (f k)) (P 0) := by
    have H := dist_triangle (Q k) (P (f k)) (P 0)
    linarith only [H,hDist k hL₁,hStart,hg]
  have hEnd' : γ ≤ dist (P (f k)) (P p.length) := by
    have H := dist_triangle (Q k) (P (f k)) (P p.length)
    linarith only [H,hDist k hL₁,hEnd,hg]
  have hk' : 0 < f k := by
    by_contra! h
    have hh : f k = 0 := by omega
    rw [hh,dist_self] at hStart'
    exact (not_le_of_gt hγ) hStart'
  have hD : 16*a < dist (P (f m₁)) (P (f m₂)) := by
    have H := (abs_le.mp (hBoth m₁ m₂ hD₁ hD₂)).2
    change 16*a' < dist (Q m₁) (Q m₂) at hFar
    linarith only [H,hFar,hA]
  have hkl' : f k < f l := by
    have H := hOrder k l hkl.le hL₂
    by_contra! hn
    have h₀ : f m₁ = f m₂ := by
      have h₁ := hOrder k m₁ hkm₁ hD₁
      have h₂ := hOrder m₁ l hm₁l hL₂
      have h₃ := hOrder k m₂ hkm₂ hD₂
      have h₄ := hOrder m₂ l hm₂l hL₂
      omega
    rw [h₀,dist_self] at hD
    linarith only [hD,ha]
  have hl' : f l < p.length := by
    have hh := hBound l hL₂
    by_contra! hn
    have hh' : f l = p.length := by omega
    have H := hDist l hL₂
    rw [hh'] at H
    change dist (Q k) (Q l) ≤ δ' at hNear
    have H' := dist_triangle (Q k) (Q l) (P p.length)
    linarith only [hEnd,hNear,H,H',hEndMargin]
  have hNear' : dist (P (f k)) (P (f l)) ≤ δ := by
    have H := (abs_le.mp (hBoth k l hL₁ hL₂)).1
    change dist (Q k) (Q l) ≤ δ' at hNear
    linarith only [H,hNear,hδ]
  exact hClean ⟨f k,f l,f m₁,f m₂,hk',hkl',hl',
    hOrder k m₁ hkm₁ hD₁,hOrder m₁ l hm₁l hL₂,hOrder k m₂ hkm₂ hD₂,hOrder m₂ l hm₂l hL₂,
    hNear',hStart',hEnd',hD⟩

#print axioms no_equilateralShortcutViolation_of_orderedWithin

end KiwiLean.R404.Triangular
