module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.P1a
open Set Filter Matrix
open scoped BigOperators Topology

def chartBlock {J I : Type*} (cols : J→I) (rows : J→I→ℝ) : Matrix J J ℝ :=
  fun i j => rows i (cols j)

def chartHead {J I : Type*} (cols : J→I) (head : I→ℝ) : Matrix Unit J ℝ :=
  fun _ j => head (cols j)

def chartExtended {J I : Type*} (cols : J→I) (head : I→ℝ) (rows : J→I→ℝ)
    (i : I) : Matrix (Unit⊕J) (Unit⊕J) ℝ :=
  Matrix.fromBlocks (fun _ _ => head i) (chartHead cols head) (fun j _ => rows j i)
    (chartBlock cols rows)

noncomputable def chartCoeffs {J I : Type*} [Fintype J] [DecidableEq J]
    (cols : J→I) (head : I→ℝ) (rows : J→I→ℝ) (j : J) : ℝ :=
  -((chartHead cols head)*(chartBlock cols rows)⁻¹) () j

/-- In a nonsingular column chart, vanishing of the enlarged minors
determines the same row dependence on every column. -/
theorem chartCoeffs_relation {J I : Type*} [Fintype J] [DecidableEq J]
    (cols : J→I) (head : I→ℝ) (rows : J→I→ℝ)
    (hdet : (chartBlock cols rows).det≠0)
    (hz : ∀ i,(chartExtended cols head rows i).det=0) :
    ∀ i,head i+∑ j,chartCoeffs cols head rows j*rows j i=0 := by
  intro i
  let D := chartBlock cols rows
  let B := chartHead cols head
  let C : Matrix J Unit ℝ := fun j _ => rows j i
  let A : Matrix Unit Unit ℝ := fun _ _ => head i
  let := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  have H := Matrix.det_fromBlocks₂₂ A B C D
  rw [Matrix.invOf_eq_nonsing_inv] at H
  have H0 := hz i
  change (Matrix.fromBlocks A B C D).det=0 at H0
  rw [H0,Matrix.det_unique (A - B * D⁻¹ * C)] at H
  have HR : head i-((B*D⁻¹)*C) () ()=0 := by
    have H' := (mul_eq_zero.mp H.symm).resolve_left hdet
    exact H'
  rw [Matrix.mul_apply] at HR
  change head i - ∑ j,(B*D⁻¹) () j*rows j i=0 at HR
  simpa only [chartCoeffs,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg] using HR

theorem chartCoeffs_of_relation {J I : Type*} [Fintype J] [DecidableEq J]
    (cols : J→I) (head : I→ℝ) (rows : J→I→ℝ)
    (hdet : (chartBlock cols rows).det≠0)
    (c : J→ℝ) (hc : ∀ i,head i+∑ j,c j*rows j i=0) :
    ∀ j,chartCoeffs cols head rows j=c j := by
  let D := chartBlock cols rows
  let B := chartHead cols head
  let Q : Matrix Unit J ℝ := fun _ j => c j
  have H : Q*D = -B := by
    ext x y
    have HH := hc (cols y)
    change (∑ j,c j*rows j (cols y)) = -head (cols y)
    linarith
  have HQ : Q = (-B)*D⁻¹ := by
    rw [←H,Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hdet)]
  intro j
  change -((B*D⁻¹) () j)=Q () j
  rw [HQ,Matrix.neg_mul,Matrix.neg_apply]

theorem chartCoeffs_continuousAt {Z J I : Type*} [TopologicalSpace Z] [Fintype J] [DecidableEq J]
    (cols : J→I) (head : Z→I→ℝ) (rows : Z→J→I→ℝ)
    (hh : ∀ i,Continuous fun z => head z i) (hr : ∀ j i,Continuous fun z => rows z j i)
    (z₀ : Z) (hdet : (chartBlock cols (rows z₀)).det≠0) (j : J) :
    ContinuousAt (fun z => chartCoeffs cols (head z) (rows z) j) z₀ := by
  let D (z : Z) := chartBlock cols (rows z)
  let B (z : Z) := chartHead cols (head z)
  have hD : Continuous D := continuous_matrix (fun i j => hr i (cols j))
  have hB : Continuous B := continuous_matrix (fun _ j => hh (cols j))
  have hInv : ContinuousAt (fun z => (D z)⁻¹) z₀ := by
    have hi : ContinuousAt Ring.inverse (D z₀).det :=
      (continuousAt_inv₀ hdet).congr (Eventually.of_forall fun x => (Ring.inverse_eq_inv x).symm)
    exact (continuousAt_matrix_inv (D z₀) hi).comp hD.continuousAt
  have hM : ContinuousAt (fun z => B z*(D z)⁻¹) z₀ := ((continuous_fst.matrix_mul continuous_snd).continuousAt).comp (hB.continuousAt.prodMk hInv)
  exact (((continuous_apply j).continuousAt.comp ((continuous_apply ()).continuousAt.comp hM))).neg

/-- A positive circuit persists in a neighborhood whenever its enlarged
minors remain zero there and its independent column chart stays nonzero. -/
theorem positive_chart_relation_persists {Z J I : Type*} [TopologicalSpace Z] [Fintype J]
    [DecidableEq J] (cols : J→I) (head : Z→I→ℝ) (rows : Z→J→I→ℝ)
    (hh : ∀ i,Continuous fun z => head z i) (hr : ∀ j i,Continuous fun z => rows z j i)
    (z₀ : Z) (hdet : (chartBlock cols (rows z₀)).det≠0)
    (hz : ∀ᶠ z in 𝓝 z₀,∀ i,(chartExtended cols (head z) (rows z) i).det=0)
    (c : J→ℝ) (hc : ∀ j,0<c j)
    (hrel : ∀ i,head z₀ i+∑ j,c j*rows z₀ j i=0) :
    ∀ᶠ z in 𝓝 z₀, ∃ d : J→ℝ, (∀ j,0<d j) ∧ ∀ i,head z i+∑ j,d j*rows z j i=0 := by
  let D (z : Z) := chartBlock cols (rows z)
  let a (z : Z) := chartCoeffs cols (head z) (rows z)
  have HD : Continuous D := continuous_matrix (fun j i => hr j (cols i))
  have Hb : ∀ᶠ z in 𝓝 z₀,(D z).det≠0 := HD.matrix_det.continuousAt.eventually_ne hdet
  have Hp (j : J) : ∀ᶠ z in 𝓝 z₀,0<a z j :=
    (chartCoeffs_continuousAt cols head rows hh hr z₀ hdet j).eventually_const_lt
      (by change 0<a z₀ j; rw [show a z₀ j=c j from chartCoeffs_of_relation cols (head z₀) (rows z₀) hdet c hrel j]; exact hc j)
  filter_upwards [Hb,hz,Filter.eventually_all.mpr Hp] with z hDz hζ hpos
  exact ⟨a z,hpos,chartCoeffs_relation cols (head z) (rows z) hDz hζ⟩

#print axioms positive_chart_relation_persists
end KiwiLean.P1a
