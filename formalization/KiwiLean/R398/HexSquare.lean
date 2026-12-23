import KiwiLean.R398.HexIncidence
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Literal finite Hex dichotomy for the axis-coordinate square.
One layer of artificial black or white terminals sits outside the
square; coordinate-slab cropping removes every wired vertex. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function
open scoped Classical ENNReal
noncomputable section

def squareHexFaces (n : ℕ) : Finset HexFace :=
  (Finset.Icc (-1:ℤ) (n:ℤ)).product
    ((Finset.Icc (-1:ℤ) (n:ℤ)).product (Finset.univ : Finset Bool))

private theorem mem_squareHexFaces (n : ℕ) (i j : ℤ) (z : Bool) :
    (i,j,z) ∈ squareHexFaces n ↔ (-1 ≤ i ∧ i ≤ (n:ℤ)) ∧ (-1 ≤ j ∧ j ≤ (n:ℤ)) := by
  simp [squareHexFaces]

private theorem squareSite_bounds {n : ℕ} {a : Site} (ha : a ∈ hexSites (squareHexFaces n)) :
    (-1 ≤ a.1 ∧ a.1 ≤ (n:ℤ)+1) ∧ (-1 ≤ a.2 ∧ a.2 ≤ (n:ℤ)+1) := by
  obtain ⟨⟨i,j,z⟩,hc,h⟩ := Finset.mem_biUnion.mp ha
  have E := (mem_squareHexFaces n i j z).mp hc
  rcases E with ⟨⟨hi₀,hi₁⟩,⟨hj₀,hj₁⟩⟩
  cases z <;> simp [hexFaceSites,faceSites] at h <;> rcases h with rfl|rfl|rfl <;> omega

private theorem horizontal_hexParity (n : ℕ) (x y : ℤ) :
    hexParity (squareHexFaces n) (hEdge x y) = 1 ↔
      (-1 ≤ x ∧ x ≤ (n:ℤ)) ∧ (y = -1 ∨ y = (n:ℤ)+1) := by
  rw [hexParity_odd_of_two _ (a := (x,y,false)) (b := (x,y-1,true)) rfl (by simp)]
  simp only [mem_squareHexFaces]
  omega

private theorem vertical_hexParity (n : ℕ) (x y : ℤ) :
    hexParity (squareHexFaces n) (vEdge x y) = 1 ↔
      (-1 ≤ y ∧ y ≤ (n:ℤ)) ∧ (x = -1 ∨ x = (n:ℤ)+1) := by
  rw [hexParity_odd_of_two _ (a := (x,y,false)) (b := (x-1,y,true)) rfl (by simp)]
  simp only [mem_squareHexFaces]
  omega

private theorem diagonal_hexParity (n : ℕ) (x y : ℤ) :
    hexParity (squareHexFaces n) (dEdge x y) ≠ 1 := by
  intro H
  have E := (hexParity_odd_of_two _ (a := (x,y,false)) (b := (x,y,true)) rfl (by simp)).mp H
  simp only [mem_squareHexFaces] at E
  tauto

def wiredSquareColor (n : ℕ) (ω : Config) (z : Site) : Bool :=
  if z.1 = -1 ∨ z.1 = (n:ℤ)+1 then true
  else if z.2 = -1 ∨ z.2 = (n:ℤ)+1 then false
  else ω z

def wiredSquareWhite (n : ℕ) (ω : Config) : Set Site :=
  {z | wiredSquareColor n ω z = true}

private theorem wired_boundary_edges {n : ℕ} {ω : Config} {e : CutEdge}
    (h : hexParity (squareHexFaces n) e = 1) (cut : isCutEdge (wiredSquareWhite n ω) e) :
    e = hEdge (-1) (-1) ∨ e = hEdge (n:ℤ) (-1) ∨
      e = hEdge (-1) ((n:ℤ)+1) ∨ e = hEdge (n:ℤ) ((n:ℤ)+1) := by
  obtain ⟨x,y,z⟩ := e
  cases z
  · have H := (horizontal_hexParity n x y).mp h
    have Hx : x = -1 ∨ x = (n:ℤ) := by
      by_contra! no
      have e1 : ¬(x = -1 ∨ x = (n:ℤ)+1) := by omega
      have e2 : ¬(x+1 = -1 ∨ x+1 = (n:ℤ)+1) := by omega
      exact (isCutEdge_iff _ _).mp cut (by
        change wiredSquareColor n ω (x,y) = true ↔ wiredSquareColor n ω (x+1,y) = true
        unfold wiredSquareColor
        rw [ite_eq_right e1,ite_eq_right e2,ite_eq_left H.2,ite_eq_left H.2])
    rcases Hx with rfl|rfl <;> rcases H.2 with rfl|rfl <;> simp [hEdge]
  · have H := (vertical_hexParity n x y).mp h
    exact False.elim ((isCutEdge_iff _ _).mp cut (by
      change wiredSquareColor n ω (x,y) = true ↔ wiredSquareColor n ω (x,y+1) = true
      simp only [wiredSquareColor,H.2,ite_eq_left]))
  · exact False.elim (diagonal_hexParity n x y h)

private theorem crop_wiredWhite {n : ℕ} (hn : 0 < n) {ω : Config} {l r : Site}
    (hl : l.1 = -1) (hr : r.1 = (n:ℤ)+1)
    (p : Walk (wiredSquareWhite n ω ∩ hexSites (squareHexFaces n)) l r) :
    ω ∈ horizontalRect 0 0 n n := by
  obtain ⟨a,b,ha,hb,w⟩ := p.crosses_coordinate_slab (by omega : (0:ℤ) < n)
    (by omega : l.1 ≤ 0) (by omega : (n:ℤ) ≤ r.1)
  refine ⟨a,b,ha,by simpa using hb,w.mono ?_⟩
  intro z hz
  have hb₀ : 0 ≤ z.1 := hz.2.1
  have hb₁ : z.1 ≤ (n:ℤ) := hz.2.2
  have e : ¬(z.1 = -1 ∨ z.1 = (n:ℤ)+1) := by omega
  have color : wiredSquareColor n ω z = true := hz.1.1
  have cy : ¬(z.2 = -1 ∨ z.2 = (n:ℤ)+1) := by
    intro hy
    simp [wiredSquareColor,e,hy] at color
  have bd := (squareSite_bounds hz.1.2).2
  refine ⟨?_,⟨⟨hb₀,by simpa using hb₁⟩,?_⟩⟩
  · change ω z = true
    unfold wiredSquareColor at color
    rw [ite_eq_right e,ite_eq_right cy] at color
    exact color
  · change 0 ≤ z.2 ∧ z.2 ≤ 0+(n:ℤ)
    omega

private theorem crop_wiredBlack {n : ℕ} (hn : 0 < n) {ω : Config} {b t : Site}
    (hb : b.2 = -1) (ht : t.2 = (n:ℤ)+1)
    (p : Walk ((wiredSquareWhite n ω)ᶜ ∩ hexSites (squareHexFaces n)) b t) :
    R398.flipColors ω ∈ verticalRect 0 0 n n := by
  obtain ⟨a,b',ha,hb',w⟩ := p.crosses_row_slab (by omega : (0:ℤ) < n)
    (by omega : b.2 ≤ 0) (by omega : (n:ℤ) ≤ t.2)
  refine ⟨a,b',ha,by simpa using hb',w.mono ?_⟩
  intro z hz
  have hb₀ : 0 ≤ z.2 := hz.2.1
  have hb₁ : z.2 ≤ (n:ℤ) := hz.2.2
  have e : ¬(z.2 = -1 ∨ z.2 = (n:ℤ)+1) := by omega
  have color : ¬ wiredSquareColor n ω z = true := hz.1.1
  have cx : ¬(z.1 = -1 ∨ z.1 = (n:ℤ)+1) := by
    intro hx
    simp [wiredSquareColor,hx] at color
  have bd := (squareSite_bounds hz.1.2).1
  refine ⟨?_,⟨?_,⟨hb₀,by simpa using hb₁⟩⟩⟩
  · unfold wiredSquareColor at color
    rw [ite_eq_right cx,ite_eq_right e] at color
    change (!ω z) = true
    rw [Bool.eq_false_of_not_eq_true color]
    rfl
  · change 0 ≤ z.1 ∧ z.1 ≤ 0+(n:ℤ)
    omega

private theorem start_white (n : ℕ) (ω : Config) :
    cutOutside (wiredSquareWhite n ω)ᶜ (hEdge (-1) (-1)) = (-1,-1) := by
  simp [cutOutside,wiredSquareWhite,wiredSquareColor,hEdge,cutEdgeStart]

private theorem start_black (n : ℕ) (ω : Config) :
    cutOutside (wiredSquareWhite n ω) (hEdge (-1) (-1)) = (0,-1) := by
  simp [cutOutside,wiredSquareWhite,wiredSquareColor,hEdge,cutEdgeStart,cutEdgeEnd]

private theorem right_white (n : ℕ) (ω : Config) {y : ℤ}
    (hy : y = -1 ∨ y = (n:ℤ)+1) :
    cutOutside (wiredSquareWhite n ω)ᶜ (hEdge (n:ℤ) y) = ((n:ℤ)+1,y) := by
  have e : ¬ ((n:ℤ) = -1 ∨ (n:ℤ) = (n:ℤ)+1) := by omega
  have c : wiredSquareColor n ω ((n:ℤ),y) = false := by
    unfold wiredSquareColor
    rw [ite_eq_right e,ite_eq_left hy]
  have E : cutEdgeStart (hEdge (n:ℤ) y) ∈ (wiredSquareWhite n ω)ᶜ := by
    change ¬ wiredSquareColor n ω ((n:ℤ),y) = true
    rw [c]
    exact Bool.false_ne_true
  unfold cutOutside
  rw [ite_eq_left E]
  rfl

private theorem top_black (n : ℕ) (ω : Config) :
    cutOutside (wiredSquareWhite n ω) (hEdge (-1) ((n:ℤ)+1)) = (0,(n:ℤ)+1) := by
  simp [cutOutside,wiredSquareWhite,wiredSquareColor,hEdge,cutEdgeStart,cutEdgeEnd]

/-- At every mesh size, at least one of the two opposite-color
crossings in the exact n-by-n triangular rhombus exists. -/
theorem hex_square_crossing_dichotomy (n : ℕ) (hn : 0 < n) (ω : Config) :
    ω ∈ horizontalRect 0 0 n n ∨ R398.flipColors ω ∈ verticalRect 0 0 n n := by
  let F := squareHexFaces n
  let s := hEdge (-1) (-1)
  let A := wiredSquareWhite n ω
  have seed : s ∈ hexEdges F := by
    apply Finset.mem_biUnion.mpr
    exact ⟨(-1,-1,false),(mem_squareHexFaces n _ _ _).mpr (by omega),
      by simp [s,hexFaceEdges,faceEdges]⟩
  have odd : hexParity F s = 1 := (horizontal_hexParity n (-1) (-1)).mpr (by omega)
  have cut : isCutEdge A s := by
    have eq : ¬(0 = -1 ∨ (0:ℤ) = (n:ℤ)+1) := by omega
    have hL : ((-1,-1):Site) ∈ A := by simp [A,wiredSquareWhite,wiredSquareColor]
    have hR : ((0,-1):Site) ∉ A := by
      change ¬ wiredSquareColor n ω (0,-1) = true
      unfold wiredSquareColor
      rw [ite_eq_right eq,ite_eq_left (Or.inl rfl : (-1:ℤ) = -1 ∨ -1 = (n:ℤ)+1)]
      exact Bool.false_ne_true
    exact Or.inl ⟨hL,hR⟩
  obtain ⟨e,_,hne,he,hcut,hrel⟩ := hexInterface_other_boundary seed odd cut
  have wr := hexInsideWalk seed cut hrel
  have br := hexOutsideWalk seed cut hrel
  rw [start_white] at wr
  rw [start_black] at br
  rcases wired_boundary_edges he hcut with rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · rw [right_white n ω (Or.inl rfl)] at wr
    exact Or.inl (crop_wiredWhite hn rfl rfl wr)
  · rw [top_black] at br
    exact Or.inr (crop_wiredBlack hn rfl rfl br)
  · rw [right_white n ω (Or.inr rfl)] at wr
    exact Or.inl (crop_wiredWhite hn rfl rfl wr)

#print axioms hex_square_crossing_dichotomy

end
end KiwiLean.R404.Triangular

