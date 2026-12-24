import KiwiLean.R404.TriangularReservoirGrid

/-! R404: FISHER §2's deterministic crossing reduction. A shell arm
has a prefix to layer 3R/4. In one of four triangular lattice
symmetries it has a subwalk crossing the corresponding rectangle,
with the walk entirely inside that rectangle. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

theorem adjacent_first_le {x y : Site} (h : adjacent x y) : y.1 ≤ x.1+1 := by
  rcases h with ⟨h₁,_⟩ | ⟨h₁,_⟩ | ⟨_,h₂⟩
  · have hh := (abs_le.mp h₁.le).2
    omega
  · omega
  · have hh := (abs_le.mp h₂.le).2
    omega

/-- A deterministic slab crossing can be cut out of any walk whose
first coordinate starts before the left boundary and ends beyond the
right boundary. Excursions back below the left boundary reset the
candidate entrance and never enter the extracted crossing. -/
theorem Walk.crosses_coordinate_slab {U : Set Site} {x y : Site}
    (h : Walk U x y) {a b : ℤ} (hab : a < b) (hx : x.1 ≤ a) (hy : b ≤ y.1) :
    ∃ u v, u.1 = a ∧ v.1 = b ∧ Walk (U ∩ {z | a ≤ z.1 ∧ z.1 ≤ b}) u v := by
  obtain ⟨hxU,hw⟩ := h
  have H (z : Site) (hwalk : ReflTransGen (fun u v => adjacent u v ∧ v ∈ U) x z) :
      (z.1 < a) ∨ (z.1 < b ∧ ∃ u, u.1 = a ∧ Walk (U ∩ {w | a ≤ w.1 ∧ w.1 ≤ b}) u z) ∨
      ∃ u v, u.1 = a ∧ v.1 = b ∧ Walk (U ∩ {w | a ≤ w.1 ∧ w.1 ≤ b}) u v := by
    induction hwalk with
    | refl =>
      by_cases hxa : x.1 < a
      · exact Or.inl hxa
      · have he : x.1 = a := by omega
        exact Or.inr (Or.inl ⟨by omega,x,he,Walk.refl ⟨hxU,by omega,by omega⟩⟩)
    | @tail z w _ he ih =>
      have hstep := adjacent_first_le he.1
      rcases ih with hz | ⟨hzb,u,hu,hW⟩ | hc
      · by_cases hw : w.1 < a
        · exact Or.inl hw
        · have heq : w.1 = a := by omega
          exact Or.inr (Or.inl ⟨by omega,w,heq,Walk.refl ⟨he.2,by omega,by omega⟩⟩)
      · by_cases hwa : w.1 < a
        · exact Or.inl hwa
        · have hwb : w.1 ≤ b := by omega
          have hWp := hW.tail he.1 ⟨he.2,not_lt.mp hwa,hwb⟩
          by_cases hlt : w.1 < b
          · exact Or.inr (Or.inl ⟨hlt,u,hu,hWp⟩)
          · exact Or.inr (Or.inr ⟨u,w,hu,by omega,hWp⟩)
      · exact Or.inr (Or.inr hc)
  rcases H y hw with h | ⟨h,_⟩ | h
  · omega
  · omega
  · exact h

def orientSite (swap negate : Bool) (x : Site) : Site :=
  let y := if swap = true then (x.2,x.1) else x
  if negate = true then -y else y

theorem adjacent_orientSite {x y : Site} (h : adjacent x y) (swap negate : Bool) :
    adjacent (orientSite swap negate x) (orientSite swap negate y) := by
  have hswap {a b : Site} (h : adjacent a b) : adjacent (a.2,a.1) (b.2,b.1) := by
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inl ⟨h.2,h.1⟩
    · have hsum' := h.1
      have hsum : b.2+b.1 = a.2+a.1 := by omega
      have hrel : b.2-a.2 = -(b.1-a.1) := by omega
      exact Or.inr (Or.inr ⟨hsum,by change |b.2-a.2| = 1; rw [hrel,abs_neg]; exact h.2⟩)
  have hneg {a b : Site} (h : adjacent a b) : adjacent (-a) (-b) := by
    have h₁ : (-b).1-(-a).1 = -(b.1-a.1) := by change -b.1- -a.1 = _; ring
    have h₂ : (-b).2-(-a).2 = -(b.2-a.2) := by change -b.2- -a.2 = _; ring
    rcases h with h | h | h
    · exact Or.inl ⟨by rw [h₁,abs_neg]; exact h.1,by simpa using h.2⟩
    · exact Or.inr (Or.inl ⟨by simpa using h.1,by rw [h₂,abs_neg]; exact h.2⟩)
    · have hsum := h.1
      exact Or.inr (Or.inr ⟨by change -b.1 + -b.2 = -a.1 + -a.2; omega,
        by rw [h₁,abs_neg]; exact h.2⟩)
  cases swap <;> cases negate <;> simp only [orientSite,Bool.false_eq_true,ite_true,ite_false]
  · exact h
  · exact hneg h
  · exact hswap h
  · exact hneg (hswap h)

theorem siteRadius_orientSite (swap negate : Bool) (x : Site) :
    siteRadius (orientSite swap negate x) = siteRadius x := by
  cases swap <;> cases negate <;>
    simp [orientSite,siteRadius,max_comm]

theorem orientSite_zero (swap negate : Bool) :
    orientSite swap negate (0 : Site) = 0 := by
  cases swap <;> cases negate <;> rfl

theorem orientSite_involutive (swap negate : Bool) : Involutive (orientSite swap negate) := by
  intro x
  cases swap <;> cases negate <;> simp [orientSite]

theorem exists_orientSite_first {x : Site} {n : ℕ} (h : siteRadius x = n) :
    ∃ swap negate : Bool, (orientSite swap negate x).1 = (n : ℤ) := by
  have he : x.1.natAbs = n ∨ x.2.natAbs = n := by
    unfold siteRadius at h
    omega
  rcases he with h₁ | h₂
  · by_cases hx : 0 ≤ x.1
    · exact ⟨false,false,by change x.1 = _; omega⟩
    · exact ⟨false,true,by change -x.1 = _; omega⟩
  · by_cases hx : 0 ≤ x.2
    · exact ⟨true,false,by change x.2 = _; omega⟩
    · exact ⟨true,true,by change -x.2 = _; omega⟩

/-- The oriented rectangle used in the attachment counting argument
for R=4s. In the first coordinate its interval is [R/4,R/2], and
in the second coordinate it is [-3R/4,3R/4]. -/
def attachmentRectangle (s : ℕ) : Set Site :=
  Icc (s : ℤ) (2*(s : ℤ)) ×ˢ Icc (-(3*(s : ℤ))) (3*(s : ℤ))

theorem radius_arm_crosses_attachmentRectangle {s : ℕ} (hs : 0 < s) {ω : Config}
    (h : (4*s : ℕ) ≤ clusterRadius ω) :
    ∃ swap negate : Bool, ∃ u v : Site,
      u.1 = (s : ℤ) ∧ v.1 = 2*(s : ℤ) ∧
        Walk (openSites (fun x => ω (orientSite swap negate x)) ∩ attachmentRectangle s) u v := by
  have hreach : ((3*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω :=
    (by exact_mod_cast (show 3*s ≤ 4*s by omega) : ((3*s : ℕ) : ℝ≥0∞) ≤ (4*s : ℕ)).trans h
  obtain ⟨x,hx,hw⟩ := (le_clusterRadius_iff_hitsLayer (by omega : 0 < 3*s)).mp hreach
  obtain ⟨swap,negate,hx'⟩ := exists_orientSite_first hx
  let f := orientSite swap negate
  let U := openSites (fun z => ω (f z)) ∩ {z | siteRadius z ≤ 3*s}
  have hw' : Walk U 0 (f x) := by
    have hUV (a : Site) (ha : a ∈ openSites ω ∩ {z | siteRadius z ≤ 3*s}) : f a ∈ U :=
      ⟨by change ω (orientSite swap negate (orientSite swap negate a)) = true; rw [orientSite_involutive]; exact ha.1,
        by change siteRadius (orientSite swap negate a) ≤ 3*s; rw [siteRadius_orientSite]; exact ha.2⟩
    have hwalk : Walk U (f 0) (f x) :=
      ⟨hUV 0 hw.1, ReflTransGen.lift f
        (fun a b he => ⟨adjacent_orientSite he.1 swap negate,hUV b he.2⟩) 0 x hw.2⟩
    simpa only [f,orientSite_zero] using hwalk
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hx'' : (f x).1 = 3*(s : ℤ) := by push_cast at hx'; exact hx'
  obtain ⟨u,v,hu,hv,hwc⟩ := hw'.crosses_coordinate_slab
    (a := (s : ℤ)) (b := 2*(s : ℤ)) (by omega) (by change 0 ≤ (s : ℤ); omega) (by omega)
  refine ⟨swap,negate,u,v,hu,hv,hwc.mono ?_⟩
  intro z hz
  have hbound : z.2.natAbs ≤ 3*s := (max_le_iff.mp hz.1.2).2
  change _ ∧ ((s : ℤ) ≤ z.1 ∧ z.1 ≤ 2*(s : ℤ)) ∧ (- (3*(s : ℤ)) ≤ z.2 ∧ z.2 ≤ 3*(s : ℤ))
  exact ⟨hz.1.1,hz.2,by omega⟩

#print axioms Walk.crosses_coordinate_slab
#print axioms radius_arm_crosses_attachmentRectangle

end KiwiLean.R404.Triangular
