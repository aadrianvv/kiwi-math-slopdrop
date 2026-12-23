import KiwiLean.S0002.HomogeneousCell
import KiwiLean.S0002.HomogeneousPacked0
import KiwiLean.S0002.HomogeneousPacked1
import KiwiLean.S0002.HomogeneousPacked2
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FunProp

/-! Covers the actual closed parameter square by three rectangles. The only
numerical inputs are the exact packed table identities. -/
namespace KiwiLean.S0002.HomogeneousSquare
open DensePolyCertificate HomogeneousInput HomogeneousBridge HomogeneousCell
noncomputable section

def xNormal (u v : ℝ) : ℝ := 1-u/2-(2/3)*(1-u)*v
def yNormal (u v : ℝ) : ℝ := u/2+(1/3)*(1-u)*v
def zNormal (u v : ℝ) : ℝ := (1/3)*(1-u)*v

def squareValue (u v : ℝ) : ℝ := normalizedSum
  (rad (xNormal u v) (yNormal u v) (zNormal u v))
  (triple (xNormal u v) (yNormal u v) (zNormal u v)) terms

private lemma eval_XYZ0 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X0/(24*evalPoly x y L)=xNormal (x/(1+x)/2) (y/(1+y)/2) ∧
  evalPoly x y Y0/(24*evalPoly x y L)=yNormal (x/(1+x)/2) (y/(1+y)/2) ∧
  evalPoly x y Z0/(24*evalPoly x y L)=zNormal (x/(1+x)/2) (y/(1+y)/2) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  simp [X0,Y0,Z0,evalPoly,evalRow,L,xNormal,yNormal,zNormal]
  constructor <;> try constructor <;> field_simp [hx',hy'] <;> ring

private lemma eval_XYZ1 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X1/(24*evalPoly x y L)=xNormal (x/(1+x)/2) ((1+y/(1+y))/2) ∧
  evalPoly x y Y1/(24*evalPoly x y L)=yNormal (x/(1+x)/2) ((1+y/(1+y))/2) ∧
  evalPoly x y Z1/(24*evalPoly x y L)=zNormal (x/(1+x)/2) ((1+y/(1+y))/2) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  simp [X1,Y1,Z1,evalPoly,evalRow,L,xNormal,yNormal,zNormal]
  constructor <;> try constructor <;> field_simp [hx',hy'] <;> ring

private lemma eval_XYZ2 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X2/(24*evalPoly x y L)=xNormal ((1+x/(1+x))/2) (y/(1+y)) ∧
  evalPoly x y Y2/(24*evalPoly x y L)=yNormal ((1+x/(1+x))/2) (y/(1+y)) ∧
  evalPoly x y Z2/(24*evalPoly x y L)=zNormal ((1+x/(1+x))/2) (y/(1+y)) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  simp [X2,Y2,Z2,evalPoly,evalRow,L,xNormal,yNormal,zNormal]
  constructor <;> try constructor <;> field_simp [hx',hy'] <;> ring

lemma terms_valid : valid terms = true := by decide +kernel

theorem chart0 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue (x/(1+x)/2) (y/(1+y)/2) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ0 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X0 Y0 Z0 terms_valid (HomogeneousPacked0.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

theorem chart1 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue (x/(1+x)/2) ((1+y/(1+y))/2) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ1 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X1 Y1 Z1 terms_valid (HomogeneousPacked1.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

theorem chart2 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue ((1+x/(1+x))/2) (y/(1+y)) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ2 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X2 Y2 Z2 terms_valid (HomogeneousPacked2.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

private lemma ratio_inverse {s : ℝ} (hs : 0≤s) (hs' : s<1) :
    ∃ x : ℝ, 0≤x ∧ x/(1+x)=s := by
  refine ⟨s/(1-s),div_nonneg hs (by linarith),?_⟩
  have hn : 1-s≠0 := by linarith
  field_simp [hn]
  ring

/-- Strictly below the upper coordinates in each box; lower edges are allowed. -/
theorem box0 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue (s/2) (t/2) := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart0 x y hx hy

theorem box1 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue (s/2) ((1+t)/2) := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart1 x y hx hy

theorem box2 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue ((1+s)/2) t := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart2 x y hx hy

end
end KiwiLean.S0002.HomogeneousSquare
