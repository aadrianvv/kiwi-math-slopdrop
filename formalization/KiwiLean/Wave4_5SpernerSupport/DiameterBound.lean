import KiwiLean.Wave4_5SpernerSupport.MixedCoefficient
import KiwiLean.Wave4_5SpernerSupport.FacetLedger

namespace KiwiLean.Wave4_5

open Finset Matrix Polynomial InnerProductSpace
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

noncomputable def baryPoint (b : Module.Basis (Fin d) ℝ E) (x : Fin (d+1) → ℝ) : E :=
  b.equivFun.symm (fun i => x i.succ)

def unitLabel {d : ℕ} (a : Fin (d+1)) (i : Fin (d+1)) : ℝ :=
  if i = a then 1 else 0

noncomputable def blend {d : ℕ} (t : ℝ) (x : Fin (d+1) → ℝ) (a : Fin (d+1)) (i : Fin (d+1)) : ℝ :=
  (x i + t * unitLabel a i) / (1+t)

theorem blend_col_sum {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (x : Fin (d+1) → ℝ)
    (a : Fin (d+1)) (hx : ∑ i, x i = 1) : ∑ i, blend t x a i = 1 := by
  simp only [blend, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hx,unitLabel]
  have HE : (∑ i : Fin (d+1), if i = a then (1 : ℝ) else 0) = 1 := by simp
  rw [HE,mul_one,div_self (by positivity : 1+t ≠ 0)]

theorem blend_preserves_zero {d : ℕ} (t : ℝ) (x : Fin (d+1) → ℝ)
    (a : Fin (d+1)) (h : x a ≠ 0) (i : Fin (d+1)) (hi : x i = 0) :
    blend t x a i = 0 := by
  have he : i ≠ a := fun e => h (e ▸ hi)
  simp [blend,unitLabel,hi,he]

theorem baryPoint_blend (b : Module.Basis (Fin d) ℝ E)
    (t : ℝ) (x : Fin (d+1) → ℝ) (a : Fin (d+1)) :
    baryPoint b (blend t x a) =
      (1+t)⁻¹ • (baryPoint b x + t • baryPoint b (unitLabel a)) := by
  unfold baryPoint
  rw [← map_smul b.equivFun.symm t, ← map_add b.equivFun.symm,
    ← map_smul b.equivFun.symm (1+t)⁻¹]
  congr 1
  funext i
  simp [blend,div_eq_mul_inv,mul_comm]

theorem bary_det_euclidean {V : Type*} (b : Module.Basis (Fin d) ℝ E)
    (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (q : V → Fin (d+1) → ℝ) (w : Fin (d+1) → V)
    (hs : ∀ j, ∑ i, q (w j) i = 1) :
    ω (fun i => baryPoint b (q (w i.succ)) - baryPoint b (q (w 0))) =
      ω b * (BaryMatrix q w).det := by
  let z (i : Fin d) := baryPoint b (q (w i.succ)) - baryPoint b (q (w 0))
  have hM : b.toMatrix z =
      Matrix.of (fun i j : Fin d => BaryMatrix q w i.succ j.succ - BaryMatrix q w i.succ 0) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change b.equivFun (z j) i = _
    rw [show z j = b.equivFun.symm (fun k : Fin d => q (w j.succ) k.succ - q (w 0) k.succ) by
      unfold z baryPoint
      rw [← map_sub]; rfl]
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change ω z = _
  calc
    _ = ω b * b.det z := by
      have H := ω.eq_smul_basis_det b
      conv_lhs => rw [H]
      rfl
    _ = _ := by
      rw [Module.Basis.det_apply,hM,← affine_det_eq]
      exact hs

theorem affine_ledger_conservation {V : Type*}
    (b : Module.Basis (Fin d) ℝ E) (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ)
    (c : OrientChain d V) (p : V → Fin (d+1) → ℝ) (l : V → Fin (d+1))
    (ledger : FacetLedger d c p) (hS : ∀ v, p v (l v) ≠ 0)
    (hp : ∀ v, Active c v → ∑ i, p v i = 1) (t : ℝ) (ht : 0 ≤ t) :
    chainEval c (fun w => ω ((fun i => baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))) +
        t • (fun i => baryPoint b (unitLabel (l (w i.succ))) - baryPoint b (unitLabel (l (w 0)))))) =
      (1+t)^d * ω b := by
  let q (v : V) := blend t (p v) (l v)
  have hq (v : V) (hv : Active c v) : ∑ i, q v i = 1 := blend_col_sum t ht _ _ (hp v hv)
  have hs := ledger_det_mass ledger q hq (fun v i hi => blend_preserves_zero t _ _ (hS v) i hi)
  have Hcalc : chainEval c (fun w => ω ((fun i => baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))) +
      t • (fun i => baryPoint b (unitLabel (l (w i.succ))) - baryPoint b (unitLabel (l (w 0)))))) = ((1+t)^d * ω b) * chainEval c (fun w => (BaryMatrix q w).det) := by
    unfold chainEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    let z := (fun i : Fin d => baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))) +
          t • (fun i : Fin d => baryPoint b (unitLabel (l (w i.succ))) - baryPoint b (unitLabel (l (w 0))))
    have he := bary_det_euclidean b ω q w (fun j => hq (w j) ⟨w, hw, j, rfl⟩)
    have Hfun : (fun i : Fin d => baryPoint b (q (w i.succ)) - baryPoint b (q (w 0))) =
        (1+t)⁻¹ • z := by
      funext i
      dsimp [q,z]
      rw [baryPoint_blend,baryPoint_blend,← smul_sub]
      congr 1
      module
    rw [Hfun] at he
    change ω.toMultilinearMap (fun i => (1+t)⁻¹ • z i) = _ at he
    rw [ω.toMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, inv_pow] at he
    have hpow : (1+t)^d ≠ 0 := by positivity
    change c.multiplicity w * ω z = _
    calc
      _ = c.multiplicity w * ((1+t)^d * (((1+t)^d)⁻¹ * ω z)) := by
        have H : (1+t)^d * (((1+t)^d)⁻¹ * ω z) = ω z := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
        rw [H]
      _ = _ := by
        change ((1+t)^d)⁻¹ * ω z = ω b * (BaryMatrix q w).det at he
        rw [he]
        ring
  rw [hs,mul_one] at Hcalc
  exact Hcalc

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

open Finset Matrix Polynomial InnerProductSpace

/-- The weighted Sperner diameter inequality for an oriented simplicial
subdivision equipped with its signed facet cancellation ledger.

Here `o.volumeForm b` is the consistently oriented determinant of the
outer simplex edge basis, i.e. d! times its Euclidean simplex volume. -/
theorem sperner_weighted_diameter_of_facetLedger {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d)]
    (b : Module.Basis (Fin d) ℝ E) (o : Orientation ℝ E (Fin d))
    (c : OrientChain d V) (p : V → Fin (d+1) → ℝ) (l : V → Fin (d+1))
    (ledger : FacetLedger d c p) (hS : ∀ v, p v (l v) ≠ 0)
    (hp : ∀ v, Active c v → ∑ i, p v i = 1)
    (hweight : ∀ w ∈ c.cells, |c.multiplicity w| ≤ 1)
    (δ : (Fin (d+1) → V) → ℝ) (D : ℝ) (hD : 0 < D)
    (hδ : ∀ w ∈ c.cells, 0 ≤ δ w)
    (hx : ∀ w ∈ c.cells, ∀ i : Fin d, ‖baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))‖ ≤ δ w)
    (hy : ∀ a z : Fin (d+1), ‖baryPoint b (unitLabel a) - baryPoint b (unitLabel z)‖ ≤ D)
    (r : ℕ) (hr : r ≤ d) :
    o.volumeForm b / D^r ≤
      ∑ w ∈ c.cells.filter (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card),
      δ w ^ (d-r) := by
  classical
  let ι := {w // w ∈ c.cells}
  let x (w : ι) (i : Fin d) := baryPoint b (p (w.val i.succ)) - baryPoint b (p (w.val 0))
  let v (a : Fin (d+1)) := baryPoint b (unitLabel a)
  let a (w : ι) := l (w.val 0)
  let lab (w : ι) (i : Fin d) := l (w.val i.succ)
  let ω := o.volumeForm
  have Hvol (t : ℝ) (ht : 0 ≤ t) :
      (∑ w : ι, c.multiplicity w.val * ω (x w + t • fun i => v (lab w i) - v (a w))) =
        (1+t)^d * ω b := by
    have Hsum := Finset.sum_coe_sort c.cells (fun w => c.multiplicity w *
      ω ((fun i => baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))) +
        t • (fun i => baryPoint b (unitLabel (l (w i.succ))) - baryPoint b (unitLabel (l (w 0))))))
    exact Hsum.trans (affine_ledger_conservation b ω c p l ledger hS hp t ht)
  have H := weighted_cell_bound ω (volumeForm_bound o) x v a lab
    (fun w => c.multiplicity w.val) (fun w => hweight w.val w.property)
    (fun w => δ w.val) D (ω b) hD (fun w => hδ w.val w.property)
    (fun w i => hx w.val w.property i) (fun w i => hy _ _) Hvol r hr
  rw [Finset.sum_filter] at H ⊢
  have Hsum := Finset.sum_coe_sort c.cells (fun w =>
    if r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card
      then δ w ^ (d-r) else 0)
  exact H.trans_eq Hsum

theorem sperner_mesh_count_of_weighted {α : Type*} (G : Finset α)
    (r d : ℕ) (δ : α → ℝ) (mesh D V : ℝ) (hmesh : 0 < mesh) (hD : 0 < D)
    (hδ : ∀ c ∈ G, 0 ≤ δ c ∧ δ c ≤ mesh)
    (h : V / D^r ≤ ∑ c ∈ G, δ c^(d-r)) :
    V / (D^r * mesh^(d-r)) ≤ (G.card : ℝ) := by
  have HP : (∑ c ∈ G, δ c^(d-r)) ≤ ∑ _c ∈ G, mesh^(d-r) := by
    apply Finset.sum_le_sum
    intro c hc
    exact pow_le_pow_left₀ (hδ c hc).1 (hδ c hc).2 _
  have HE : (∑ _c ∈ G, mesh^(d-r)) = (G.card : ℝ) * mesh^(d-r) := by simp
  rw [HE] at HP
  have hD' : 0 < D^r := pow_pos hD _
  have hmesh' : 0 < mesh^(d-r) := pow_pos hmesh _
  apply (div_le_iff₀ (mul_pos hD' hmesh')).2
  have H := (div_le_iff₀ hD').1 (h.trans HP)
  linarith only [H, show (G.card : ℝ) * mesh^(d-r) * D^r = (G.card : ℝ) * (D^r * mesh^(d-r)) by ring]

end KiwiLean.Wave4_5
