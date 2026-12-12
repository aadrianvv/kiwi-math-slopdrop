module

public import KiwiLean.P1aSupport.P1aIndependentMinor
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace KiwiLean.P1a
open Set Filter Matrix
open scoped BigOperators Topology

/-- At a generic parameter every square minor vanishing there vanishes
identically. Repeated row or column selections add no conditions. -/
def MatrixGenericAt {Z R C : Type*} (M : Z→R→C→ℝ) (z₀ : Z) : Prop :=
  ∀ (n : ℕ) (rows : Fin n→R) (cols : Fin n→C),
    (show Matrix (Fin n) (Fin n) ℝ from fun i j => M z₀ (rows i) (cols j)).det=0 →
      ∀ z,(show Matrix (Fin n) (Fin n) ℝ from fun i j => M z (rows i) (cols j)).det=0

theorem MatrixGenericAt.along {Z R C K : Type*} [Fintype K] [DecidableEq K]
    {M : Z→R→C→ℝ} {z₀ : Z} (h : MatrixGenericAt M z₀)
    (rows : K→R) (cols : K→C)
    (h0 : (show Matrix K K ℝ from fun i j => M z₀ (rows i) (cols j)).det=0) :
    ∀ z,(show Matrix K K ℝ from fun i j => M z (rows i) (cols j)).det=0 := by
  let e := (Fintype.equivFin K).symm
  have H (z : Z) :
      (show Matrix (Fin (Fintype.card K)) (Fin (Fintype.card K)) ℝ from
        fun i j => M z (rows (e i)) (cols (e j))).det =
      (show Matrix K K ℝ from fun i j => M z (rows i) (cols j)).det :=
    Matrix.det_submatrix_equiv_self e (show Matrix K K ℝ from fun i j => M z (rows i) (cols j))
  intro z
  rw [←H z]
  exact h _ (rows ∘ e) (cols ∘ e) ((H z₀).trans h0) z

theorem no_separator_near_generic {Z R C : Type*} [TopologicalSpace Z] [Finite R] [Fintype C]
    (M : Z→R→C→ℝ) (hM : ∀ i j,Continuous (fun z => M z i j))
    (z₀ : Z) (hg : MatrixGenericAt M z₀)
    (h0 : ¬∃ f : (C→ℝ)→L[ℝ] ℝ,∀ i,0<f (M z₀ i)) :
    ∀ᶠ z in 𝓝 z₀, ¬∃ f : (C→ℝ)→L[ℝ] ℝ,∀ i,0<f (M z i) := by
  classical
  obtain ⟨J,inst,e,w,_,hi,hw,hs,hrel⟩ := positive_circuit_of_no_separator (M z₀) h0
  have hJ : Nonempty J := by
    by_contra hn
    let := not_nonempty_iff.mp hn
    simp at hs
  obtain ⟨j₀⟩ := hJ
  let I := {i : J // i≠j₀}
  let head (z : Z) := M z (e j₀)
  let rows (z : Z) (i : I) := M z (e i.val)
  obtain ⟨cols,hdet⟩ := independent_rows_have_invertible_chart (rows z₀)
    (drop_row_independent (M z₀ ∘ e) w j₀ hi hs hrel (hw j₀).ne')
  let c (i : I) : ℝ := w i.val/w j₀
  have hc : ∀ i,0<c i := fun i => div_pos (hw i.val) (hw j₀)
  have hcI (j : C) : head z₀ j+∑ i,c i*rows z₀ i j=0 := by
    let E := Equiv.optionSubtypeNe j₀
    have H := congrFun hrel j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
    rw [←E.sum_comp (fun i => w i*M z₀ (e i) j),Fintype.sum_option] at H
    have hE0 : E none=j₀ := by simp [E,Equiv.optionSubtypeNe]
    have hE1 (i : I) : E (some i)=i.val := by simp [E,Equiv.optionSubtypeNe]
    rw [hE0] at H
    simp_rw [hE1] at H
    apply mul_left_cancel₀ (hw j₀).ne'
    rw [mul_zero,mul_add,Finset.mul_sum]
    have HH : (∑ i,w j₀*(c i*rows z₀ i j))=∑ i : I,w i.val*M z₀ (e i.val) j := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [c,rows]
      field_simp [(hw j₀).ne']
    rw [HH]
    exact H
  have hz (z : Z) (j : C) : (chartExtended cols (head z) (rows z) j).det=0 := by
    let chooseRow : Unit⊕I → R := fun i => i.elim (fun _ => e j₀) (fun x => e x.val)
    let chooseCol : Unit⊕I → C := fun i => i.elim (fun _ => j) cols
    have hext (v : Z) : chartExtended cols (head v) (rows v) j =
        (show Matrix (Unit⊕I) (Unit⊕I) ℝ from fun a b => M v (chooseRow a) (chooseCol b)) := by
      ext a b
      cases a <;> cases b <;> rfl
    rw [hext z]
    apply hg.along chooseRow chooseCol _ z
    rw [←hext z₀]
    let q : Unit⊕I→ℝ := fun i => i.elim (fun _ => 1) c
    have hq : q≠0 := by
      intro h
      have hh := congrFun h (.inl ())
      change (1:ℝ)=0 at hh
      norm_num at hh
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨q,hq,?_⟩
    ext x
    cases x with
    | inl x =>
      cases x
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, q,
        Sum.elim_inl,Sum.elim_inr,one_mul,Pi.zero_apply]
      exact hcI j
    | inr x =>
      simp only [Matrix.vecMul, dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,q,
        Sum.elim_inl,Sum.elim_inr,one_mul,Pi.zero_apply]
      exact hcI (cols x)
  have H := positive_chart_relation_persists cols head rows
    (fun j => hM _ j) (fun i j => hM _ j) z₀ hdet (Eventually.of_forall hz) c hc hcI
  filter_upwards [H] with z h
  obtain ⟨d,hd,hrelz⟩ := h
  rintro ⟨f,hf⟩
  have H0 : head z+∑ i,d i • rows z i=0 := by
    ext j
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hrelz j
  have HH := congrArg f H0
  simp only [map_add,map_sum,map_smul,smul_eq_mul,map_zero] at HH
  have hr : 0 ≤ ∑ i,d i * f (rows z i) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hd i).le (hf (e i.val)).le
  have hh : 0<f (head z) := hf (e j₀)
  linarith

#print axioms no_separator_near_generic
end KiwiLean.P1a
