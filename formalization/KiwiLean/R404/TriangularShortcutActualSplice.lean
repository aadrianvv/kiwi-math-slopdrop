import KiwiLean.R404.ShortcutPathProximity
import KiwiLean.R404.TriangularEuclideanShortcut

/-! R404 SHORTCUTS §3: one literal equilateral triangular-lattice
shortcut replaces the bad detour by an actual open simple path
with the same endpoints. The packing decreases and the ordered
vertex displacement is controlled, even under loop erasure. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404.Triangular

def euclideanPathPacking {x y : Site} (R a : ℝ) (p : latticeWalkGraph.Walk x y) : ℕ :=
  shortcutListPackingCount (p.support.map (scaledEquilateral R)) a

private theorem exists_latticeGraphWalk_from_walk {U : Set Site} {x y : Site} (h : Walk U x y) :
    ∃ p : latticeWalkGraph.Walk x y, ∀ z ∈ p.support, z ∈ U := by
  obtain ⟨hx,hp⟩ := h
  induction hp with
  | refl => exact ⟨.nil,by simpa using hx⟩
  | @tail a b _ he ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.concat he.1,fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hu
    exact hu.elim (hp u) (fun h => h.symm ▸ he.2)

private theorem adjacent_scaledEquilateral_dist {R : ℝ} (hR : 0 < R) {x y : Site}
    (h : adjacent x y) :
    dist (scaledEquilateral R x) (scaledEquilateral R y) = R⁻¹ := by
  rw [dist_comm,dist_scaledEquilateral_eq hR,euclideanRadius_sub_of_adjacent h,one_div]

private theorem exists_interior_wide_indices {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (hMesh : R⁻¹ ≤ a)
    {x y : Site} (p : latticeWalkGraph.Walk x y) {k l m₁ m₂ : ℕ} (hkl : k < l) (hl : l ≤ p.length)
    (hkm₁ : k ≤ m₁) (hm₁l : m₁ ≤ l) (hkm₂ : k ≤ m₂) (hm₂l : m₂ ≤ l)
    (hFar : 16*a < dist (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R (p.getVert m₂))) :
    ∃ i j, k ≤ i ∧ i ≤ j ∧ j < l ∧
      12*a ≤ dist (scaledEquilateral R (p.getVert i)) (scaledEquilateral R (p.getVert j)) := by
  let f (i : ℕ) := scaledEquilateral R (p.getVert i)
  let u := min m₁ (l-1)
  let v := min m₂ (l-1)
  have hClip {m : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ l) :
      k ≤ min m (l-1) ∧ min m (l-1) < l ∧ dist (f m) (f (min m (l-1))) ≤ a := by
    refine ⟨le_min h₁ (by omega),(min_le_right _ _).trans_lt (by omega),?_⟩
    by_cases hn : m < l
    · rw [min_eq_left (show m ≤ l-1 by omega),dist_self]
      exact ha.le
    · have he : m = l := by omega
      rw [he,min_eq_right (Nat.sub_le ..),dist_comm]
      have h := p.adj_getVert_succ (show l-1 < p.length by omega)
      rw [show l-1+1=l by omega] at h
      change dist (scaledEquilateral R (p.getVert (l-1))) (scaledEquilateral R (p.getVert l)) ≤ a
      rw [adjacent_scaledEquilateral_dist hR h]
      exact hMesh
  obtain ⟨hu₁,hu₂,hu₃⟩ := hClip hkm₁ hm₁l
  obtain ⟨hv₁,hv₂,hv₃⟩ := hClip hkm₂ hm₂l
  have H₁ := dist_triangle (f m₁) (f u) (f m₂)
  have H₂ := dist_triangle (f u) (f v) (f m₂)
  rw [dist_comm (f v) (f m₂)] at H₂
  have hD : 12*a ≤ dist (f u) (f v) := by
    have H : 16*a < dist (f m₁) (f m₂) := hFar
    change dist (f m₁) (f u) ≤ a at hu₃
    change dist (f m₂) (f v) ≤ a at hv₃
    linarith only [H,H₁,H₂,hu₃,hv₃,ha]
  rcases le_total u v with h | h
  · exact ⟨u,v,hu₁,h,hv₂,hD⟩
  · exact ⟨v,u,hv₁,h,hu₂,by simpa only [dist_comm] using hD⟩

theorem exists_literal_shortened_open_path {ω : Config} {R a η : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hη : 0 ≤ η) (hMesh : R⁻¹ ≤ a) (hηa : 2*η < a)
    {x y : Site} (p : latticeWalkGraph.Walk x y) (hOpen : ∀ z ∈ p.support, z ∈ openSites ω)
    {k l m₁ m₂ : ℕ} (hkl : k < l) (hl : l ≤ p.length)
    (hkm₁ : k ≤ m₁) (hm₁l : m₁ ≤ l) (hkm₂ : k ≤ m₂) (hm₂l : m₂ ≤ l)
    (hFar : 16*a < dist (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R (p.getVert m₂)))
    (hShort : Walk (openSites ω ∩ locatedDisk R (scaledEquilateral R (p.getVert k)) η) (p.getVert k) (p.getVert l)) :
    ∃ p' : latticeWalkGraph.Walk x y, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ openSites ω) ∧
      euclideanPathPacking R a p' < euclideanPathPacking R a p ∧
      OrderedListWithin (p'.support.map (scaledEquilateral R)) (p.support.map (scaledEquilateral R)) η := by
  obtain ⟨q,hq⟩ := exists_latticeGraphWalk_from_walk hShort
  let raw := p.shortcutSplice k l q
  let p' := raw.bypass
  have hOpenRaw (z : Site) (hz : z ∈ raw.support) : z ∈ openSites ω := by
    have H := p.shortcutSplice_support (hkl.le.trans hl) hl q
    change z ∈ (p.shortcutSplice k l q).support at hz
    rw [H,List.mem_append,List.mem_append] at hz
    rcases hz with h|h|h
    · exact hOpen z (List.mem_of_mem_take h)
    · exact (hq z (List.dropLast_subset _ h)).1
    · exact hOpen z (List.mem_of_mem_drop h)
  have hNear (z : Site) (hz : z ∈ q.support) :
      dist (scaledEquilateral R z) (scaledEquilateral R (p.getVert k)) ≤ η := (hq z hz).2
  have hSmall (u : Site) (hu : u ∈ q.support) (v : Site) (hv : v ∈ q.support) :
      dist (scaledEquilateral R u) (scaledEquilateral R v) < a := by
    have H := dist_triangle (scaledEquilateral R u) (scaledEquilateral R (p.getVert k)) (scaledEquilateral R v)
    rw [dist_comm (scaledEquilateral R (p.getVert k)) (scaledEquilateral R v)] at H
    linarith only [H,hNear u hu,hNear v hv,hηa]
  obtain ⟨i,j,hki,hij,hjl,hD⟩ := exists_interior_wide_indices hR ha hMesh p hkl hl hkm₁ hm₁l hkm₂ hm₂l hFar
  have hStep (j' : ℕ) (hij' : i ≤ j') (hjj' : j' < j) :
      dist (scaledEquilateral R (p.getVert j')) (scaledEquilateral R (p.getVert (j'+1))) ≤ a := by
    rw [adjacent_scaledEquilateral_dist hR (p.adj_getVert_succ (by omega))]
    exact hMesh
  refine ⟨p',raw.bypass_isPath,fun z hz => hOpenRaw z (raw.support_bypass_subset_support hz),?_,?_⟩
  · exact shortcutGraphPackingCount_strict_of_splice p (scaledEquilateral R) hkl hl q ha hSmall
      hki hij hjl hStep hD
  · exact orderedListWithin_walkBypass_of_splice p (scaledEquilateral R) hkl hl q hη hNear

def EquilateralShortcutViolation {x y : Site} (R δ γ a : ℝ) (p : latticeWalkGraph.Walk x y) : Prop :=
  ∃ (k l m₁ m₂ : ℕ), 0 < k ∧ k < l ∧ l < p.length ∧
    k ≤ m₁ ∧ m₁ ≤ l ∧ k ≤ m₂ ∧ m₂ ≤ l ∧
    dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert l)) ≤ δ ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert 0)) ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert p.length)) ∧
    16*a < dist (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R (p.getVert m₂))

theorem exists_open_shortening_of_good_euclidean_config {ω : Config} {R W δ γ a η : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hη : 0 ≤ η) (hMesh : R⁻¹ ≤ a) (hηa : 2*η < a)
    (hGood : ω ∉ euclideanBadShortcutEvent R W δ γ (16*a) η)
    {x y : Site} (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W)
    (hV : EquilateralShortcutViolation R δ γ a p) :
    ∃ p' : latticeWalkGraph.Walk x y, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ openSites ω) ∧
      euclideanPathPacking R a p' < euclideanPathPacking R a p ∧
      OrderedListWithin (p'.support.map (scaledEquilateral R)) (p.support.map (scaledEquilateral R)) η := by
  obtain ⟨k,l,m₁,m₂,hk,hkl,hl,hkm₁,hm₁l,hkm₂,hm₂l,hNear,hA,hB,hFar⟩ := hV
  have hShort : Walk (openSites ω ∩ locatedDisk R (scaledEquilateral R (p.getVert k)) η)
      (p.getVert k) (p.getVert l) := by
    by_contra hn
    exact hGood ⟨x,y,p,k,l,m₁,m₂,hPath,fun z hz => (hOpen z hz).1,hk,hkl,hl,hkm₁,hm₁l,hkm₂,hm₂l,
      (hOpen _ (p.getVert_mem_support k)).2,hNear,hA,hB,hFar,hn⟩
  exact exists_literal_shortened_open_path hR ha hη hMesh hηa p (fun z hz => (hOpen z hz).1)
    hkl hl.le hkm₁ hm₁l hkm₂ hm₂l hFar hShort

#print axioms exists_literal_shortened_open_path
#print axioms exists_open_shortening_of_good_euclidean_config

end KiwiLean.R404.Triangular
