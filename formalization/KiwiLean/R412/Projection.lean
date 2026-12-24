import KiwiLean.R412.OutwardPaths

/-!
# R412 §6, TREE-HOST (10): exact edge projection formula

The minimax envelope is a maximum over the two sides at each endpoint.
Its difference is twice the clipped raw score, less the edge length.
The formula holds on zero edges and at all ties.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

def clip (D z : ℝ) := max 0 (min D z)

private theorem clip_formula (A B D c : ℝ) (hD : 0 ≤ D) :
    (max (2*A+c) (2*B+c) - max (2*A+c+D) (2*B+c-D) + D) / 2 = clip D (B-A) := by
  unfold clip
  rcases le_total B A with h|h
  · rw [max_eq_left (show 2*B+c ≤ 2*A+c by linarith),
      max_eq_left (show 2*B+c-D ≤ 2*A+c+D by linarith),
      min_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  rcases le_total (B-A) D with h'|h'
  · rw [max_eq_right (show 2*A+c ≤ 2*B+c by linarith),
      max_eq_left (show 2*B+c-D ≤ 2*A+c+D by linarith),
      min_eq_right h',max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (show 2*A+c ≤ 2*B+c by linarith),
      max_eq_right (show 2*A+c+D ≤ 2*B+c-D by linarith),
      min_eq_left h',max_eq_right hD]
    ring

namespace SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E]

/-- Measured from u. On the edge it gives exactly the input coordinate. -/
def project (e : E) (p : V → ℝ) := (p (T.u e) - p (T.v e) + T.cost e) / 2

theorem project_onEdge (e : E) (t : ℝ) : T.project e (T.onEdge e t) = t := by
  simp [project,onEdge,T.start,T.finish]
  ring

/-- Side maxima are measured starting from their respective endpoints. -/
def sideMax (leaf : J → V) (z : E → ℝ) (e : E) (b : Bool) (x : V) (A : ℝ) : Prop :=
  (∃ i, T.side e (leaf i) = b ∧ T.outward z x (leaf i) = A) ∧
  (∀ i, T.side e (leaf i) = b → T.outward z x (leaf i) ≤ A)

theorem sideMax_exists [Fintype J] (leaf : J → V) (z : E → ℝ) (e : E) (b : Bool) (x : V)
    (hne : ∃ i, T.side e (leaf i) = b) : ∃ A, T.sideMax leaf z e b x A := by
  let S := univ.filter (fun i => T.side e (leaf i) = b)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,h⟩ := exists_max_image S (fun k => T.outward z x (leaf k))
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨_,⟨j,(mem_filter.mp hj).2,rfl⟩,fun k hk => h k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

variable {o : V} {leaf : J → V} {z : E → ℝ} {a b : J} {s : ℝ} {p : V → ℝ}
  {e : E} {A B : ℝ}

theorem projection (ho : ∀ f, T.side f o = false)
    (h : Balanced T.metric leaf (T.radii o leaf z) a b s p)
    (hA : T.sideMax leaf z e false (T.u e) A) (hB : T.sideMax leaf z e true (T.v e) B) :
    T.project e p = clip (T.cost e) (z e + B - A) := by
  obtain ⟨⟨i,hi,hi'⟩,hA⟩ := hA
  obtain ⟨⟨j,hj,hj'⟩,hB⟩ := hB
  let c := T.rootShift z (T.u e) - s
  let f (x : V) (k : J) := pdist T.metric x (leaf k) - T.radii o leaf z k - s
  have hu (k : J) : f (T.u e) k = 2*T.outward z (T.u e) (leaf k)+c := by
    unfold f c
    rw [T.reroot ho]
    ring
  have hv (k : J) : f (T.v e) k = f (T.u e) k +
      (if T.side e (leaf k) then -T.cost e else T.cost e) := by
    unfold f
    rw [T.across]
    ring
  have fi : f (T.u e) i = 2*A+c := by rw [hu,hi']
  have fj : f (T.u e) j = 2*(z e+B)+c := by rw [hu,T.outward_first z e hj,hj']
  have left : p (T.u e) = max (2*A+c) (2*(z e+B)+c) := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := h.envelope_eq (T.u e)
      rw [← hk,show pdist _ _ _ - _ - s = f (T.u e) k from rfl,hu]
      cases hs : T.side e (leaf k) with
      | false => exact le_max_of_le_left (by linarith [hA k hs])
      | true =>
        rw [T.outward_first z e hs]
        exact le_max_of_le_right (by linarith [hB k hs])
    · rw [← fi,← fj]
      exact max_le (h.envelope_le _ _) (h.envelope_le _ _)
  have right : p (T.v e) = max (2*A+c+T.cost e) (2*(z e+B)+c-T.cost e) := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := h.envelope_eq (T.v e)
      rw [← hk,show pdist _ _ _ - _ - s = f (T.v e) k from rfl,hv,hu]
      cases hs : T.side e (leaf k) with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact le_max_of_le_left (by linarith [hA k hs])
      | true =>
        rw [T.outward_first z e hs,ite_eq_left rfl]
        exact le_max_of_le_right (by linarith [hB k hs])
    · have h₁ : f (T.v e) i ≤ p (T.v e) := h.envelope_le _ _
      have h₂ : f (T.v e) j ≤ p (T.v e) := h.envelope_le _ _
      rw [hv,fi,hi] at h₁
      rw [hv,fj,hj] at h₂
      simp only [Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
      exact max_le h₁ (by linarith)
  rw [project,left,right]
  exact clip_formula _ _ _ _ (T.nn e)

end SplitTree
end KiwiLean.R412
