import KiwiLean.R398.HexIncidence
import KiwiLean.R398.ArmDomain

/-! Skew rectangles with a vertical mirror seam along a whole
lattice column. The height is u+2v, fixed by the triangular
reflection. All exposed edges are classified exactly. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section

def skewHeight (z : Site) : ℤ := z.1+2*z.2

def skewSites (l r lo hi : ℤ) : Set Site :=
  {z | l ≤ z.1 ∧ z.1 ≤ r ∧ lo ≤ skewHeight z ∧ skewHeight z ≤ hi}

theorem finite_skewSites (l r lo hi : ℤ) : (skewSites l r lo hi).Finite := by
  apply ((finite_Icc l r).prod (finite_Icc ((lo-r)/2) ((hi-l)/2))).subset
  intro z hz
  change l ≤ z.1 ∧ z.1 ≤ r ∧ lo ≤ skewHeight z ∧ skewHeight z ≤ hi at hz
  simp only [skewHeight] at hz
  exact ⟨⟨hz.1,hz.2.1⟩,by
    change (lo-r)/2 ≤ z.2 ∧ z.2 ≤ (hi-l)/2
    omega⟩

def reflectSkew (a : ℤ) (z : Site) : Site := (2*a-z.1,z.1+z.2-a)

theorem reflectSkew_involutive (a : ℤ) : Involutive (reflectSkew a) := by
  intro z
  apply Prod.ext <;> dsimp only [reflectSkew] <;> omega

theorem skewHeight_reflectSkew (a : ℤ) (z : Site) : skewHeight (reflectSkew a z) = skewHeight z := by
  dsimp only [skewHeight,reflectSkew]
  omega

theorem adjacent_reflectSkew {x y : Site} (a : ℤ) (h : adjacent x y) :
    adjacent (reflectSkew a x) (reflectSkew a y) := by
  have H : (2*a-y.1)-(2*a-x.1) = -(y.1-x.1) := by omega
  rcases h with hh|hv|hd
  · have K : (reflectSkew a y).1+(reflectSkew a y).2 =
        (reflectSkew a x).1+(reflectSkew a x).2 := by dsimp [reflectSkew]; omega
    exact Or.inr (Or.inr ⟨K,by simpa only [reflectSkew,H,abs_neg] using hh.1⟩)
  · have K₁ : (reflectSkew a y).1 = (reflectSkew a x).1 := by dsimp [reflectSkew]; omega
    have K₂ : (reflectSkew a y).2-(reflectSkew a x).2 = y.2-x.2 := by dsimp [reflectSkew]; omega
    exact Or.inr (Or.inl ⟨K₁,by simpa only [K₂] using hv.2⟩)
  · have K : (reflectSkew a y).2 = (reflectSkew a x).2 := by dsimp [reflectSkew]; omega
    exact Or.inl ⟨by simpa only [reflectSkew,H,abs_neg] using hd.2,K⟩

def reflectSkewConfig (a : ℤ) (ω : Config) : Config := fun x => ω (reflectSkew a x)

theorem measurePreserving_reflectSkewConfig (a : ℤ) (p : Set.Icc (0:ℝ) 1) :
    MeasurePreserving (reflectSkewConfig a) (siteLaw p) (siteLaw p) := by
  let e : Site ≃ Site := ⟨reflectSkew a,reflectSkew a,reflectSkew_involutive a,reflectSkew_involutive a⟩
  refine ⟨Measurable.of_eval (fun x => measurable_pi_apply (reflectSkew a x)),?_⟩
  have heF : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e) : Config → Config) =
      reflectSkewConfig a := by
    funext ω x
    let y := reflectSkew a x
    have he : e y = x := reflectSkew_involutive a x
    change MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e ω x = ω y
    exact (congrArg (MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e ω) he).symm.trans
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site => Bool) e ω y)
  rw [← heF]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site => bernoulliMeasure true false p) e

theorem Walk.reflectSkew_of_mapsTo {S U : Set Site} {x y : Site} (p : Walk S x y)
    (a : ℤ) (hs : MapsTo (reflectSkew a) S U) : Walk U (reflectSkew a x) (reflectSkew a y) :=
  ⟨hs p.1,ReflTransGen.lift (reflectSkew a)
    (fun _ _ H => ⟨adjacent_reflectSkew a H.1,hs H.2⟩) _ _ p.2⟩

private def skewFaceOK (l r lo hi : ℤ) (c : HexFace) : Prop :=
  l ≤ c.1 ∧ c.1+1 ≤ r ∧
  lo ≤ c.1+2*c.2.1+(if c.2.2 then 1 else 0) ∧ c.1+2*c.2.1+(if c.2.2 then 3 else 2) ≤ hi

def skewHexFaces (l r lo hi : ℤ) : Finset HexFace :=
  ((Finset.Icc l (r-1)).product ((Finset.Icc ((lo-r-4)/2) ((hi-l+4)/2)).product
    (Finset.univ : Finset Bool))).filter (skewFaceOK l r lo hi)

theorem mem_skewHexFaces {l r lo hi i j : ℤ} {z : Bool} :
    (i,j,z) ∈ skewHexFaces l r lo hi ↔
      l ≤ i ∧ i+1 ≤ r ∧ lo ≤ i+2*j+(if z then 1 else 0) ∧ i+2*j+(if z then 3 else 2) ≤ hi := by
  cases z <;> simp [skewHexFaces,skewFaceOK] <;> omega

theorem hexSites_skewHexFaces_subset (l r lo hi : ℤ) :
    hexSites (skewHexFaces l r lo hi) ⊆ skewSites l r lo hi := by
  intro x hx
  obtain ⟨⟨i,j,z⟩,hc,h⟩ := Finset.mem_biUnion.mp hx
  have H := mem_skewHexFaces.mp hc
  change l ≤ x.1 ∧ x.1 ≤ r ∧ lo ≤ skewHeight x ∧ skewHeight x ≤ hi
  cases z <;> simp [hexFaceSites,faceSites] at h <;> rcases h with rfl|rfl|rfl <;>
    simp [skewHeight] at H ⊢ <;> omega

theorem skew_horizontal_odd {l r lo hi i j : ℤ} (h : lo+2 ≤ hi) :
    hexParity (skewHexFaces l r lo hi) (hEdge i j) = 1 ↔
      l ≤ i ∧ i+1 ≤ r ∧ (i+2*j = lo ∨ i+2*j+1 = hi) := by
  rw [hexParity_odd_of_two _ (a := (i,j,false)) (b := (i,j-1,true)) rfl (by simp)]
  simp [mem_skewHexFaces]
  omega

theorem skew_vertical_odd {l r lo hi i j : ℤ} (h : l < r) :
    hexParity (skewHexFaces l r lo hi) (vEdge i j) = 1 ↔
      lo ≤ i+2*j ∧ i+2*j+2 ≤ hi ∧ (i = l ∨ i = r) := by
  rw [hexParity_odd_of_two _ (a := (i,j,false)) (b := (i-1,j,true)) rfl (by simp)]
  simp [mem_skewHexFaces]
  omega

theorem skew_diagonal_odd {l r lo hi i j : ℤ} (h : lo+2 ≤ hi) :
    hexParity (skewHexFaces l r lo hi) (dEdge i j) = 1 ↔
      l ≤ i ∧ i+1 ≤ r ∧ (i+2*j+1 = lo ∨ i+2*j+2 = hi) := by
  rw [hexParity_odd_of_two _ (a := (i,j,false)) (b := (i,j,true)) rfl (by simp)]
  simp [mem_skewHexFaces]
  omega

#print axioms measurePreserving_reflectSkewConfig
#print axioms skew_horizontal_odd
#print axioms skew_vertical_odd
#print axioms skew_diagonal_odd

end
end KiwiLean.R404.Triangular

