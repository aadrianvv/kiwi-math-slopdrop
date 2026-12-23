import KiwiLean.S0007.SpanningSwitch

/-! Discarding edges and vertices: the old support may be a proper subset.
This discharges all resistance and degree-mass hypotheses of equation (6)
on arbitrary actual finite simple graphs. The old network need not be an
induced graph, nor need it span. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def extendWeight (W : Type*) (d : V → ℝ) : V ⊕ W → ℝ := Sum.elim d (fun _ ↦ 0)

omit [DecidableEq V] [DecidableEq W] in
lemma mass_extend (d : V → ℝ) :
    weightMass (extendWeight W d) = weightMass d := by
  simp [weightMass,extendWeight,Fintype.sum_sum_type]

omit [DecidableEq V] [DecidableEq W] in
lemma weightedNumerator_extend (d : V → ℝ) (R : V⊕W → V⊕W → ℝ) :
    weightedNumerator (extendWeight W d) R =
    weightedNumerator d (fun i j ↦ R (.inl i) (.inl j)) := by
  simp [weightedNumerator,weightSum,extendWeight,Fintype.sum_sum_type]

/-- Restricting conductances to an embedded, possibly nonspanning
connected core of a simple graph changes Kemeny's constant upwards by
at most n times the discarded degree mass. No assumption on effective
resistance or on hitting times is needed. -/
theorem arbitrary_core_upper (J : Network V) [Nontrivial V]
    (G : SimpleGraph (V⊕W)) [DecidableRel G.Adj] (hG : G.Connected)
    (hedge : ∀ i j, J.c i j ≤ (ofGraph G hG).c (.inl i) (.inl j))
    (s : V⊕W) (t : V) :
    randomTarget (ofGraph G hG) s ≤ randomTarget J t +
      (Fintype.card (V⊕W):ℝ) * (volume (ofGraph G hG)-volume J) := by
  let C := ofGraph G hG
  let d := extendWeight W (degreeMass J)
  let D := degreeMass C
  let δ := fun x ↦ D x-d x
  let RM := fun i j : V⊕W ↦ Sum.elim (fun a ↦ Sum.elim (resistance J a) (fun _ ↦ 0) j)
    (fun _ ↦ 0) i
  have hd (x) : 0 ≤ d x := by cases x with
    | inl a => exact degreeMass_nonneg J a
    | inr _ => exact le_rfl
  have hδ (x) : 0 ≤ δ x := by
    cases x with
    | inr b => simpa [δ,d,extendWeight] using (degreeMass_nonneg C (Sum.inr b))
    | inl a =>
      apply sub_nonneg.mpr
      change degreeMass J a ≤ ∑ j : V⊕W, C.c (.inl a) j
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun b _ ↦ hedge a b)
        (Finset.sum_nonneg fun b _ ↦ C.nonneg _ _)
  have heq : d+δ=D := by ext x; change d x+(D x-d x)=D x; ring
  have hmass : weightMass d=volume J := mass_extend (degreeMass J)
  have hK : weightedK d RM = weightedK (degreeMass J) (resistance J) := by
    unfold weightedK
    rw [hmass,weightedNumerator_extend]
    rfl
  have hnn : 0 ≤ weightedK d RM := by
    rw [hK]
    exact div_nonneg (div_nonneg (weightSum_nonneg (degreeMass_nonneg J) (degreeMass_nonneg J)
      (resistance_nonneg J)) (by norm_num)) (volume_pos J).le
  have demb : ∀ i j, resistance C (.inl i) (.inl j) ≤ resistance J i j :=
    rayleigh_embedded J C Function.Embedding.inl hedge
  have hold : weightedNumerator d (resistance C) ≤ weightedNumerator d RM - 0 := by
    rw [sub_zero,weightedNumerator_extend,weightedNumerator_extend]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (demb i j)
        (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))
  have bound := added_mass_with_loss (d:=d) (δ:=δ) (R₀:=RM) (R:=resistance C)
    (n:=(Fintype.card (V⊕W):ℝ)) (by rw [hmass]; exact volume_pos J) hδ hd hnn
    (fun i j ↦ (resistance_lt_card G hG i j).le) (by positivity) hold
  rw [heq,hK] at bound
  have hmass' := weightMass_add d δ
  rw [heq,hmass] at hmass'
  change volume C = volume J+weightMass δ at hmass'
  have hmass'' : volume C-volume J=weightMass δ := by linarith only [hmass']
  rw [kemeny_eq_weighted_resistance,kemeny_eq_weighted_resistance]
  change weightedK D (resistance C) ≤ weightedK (degreeMass J) (resistance J) +
    _ * (volume C-volume J)
  simpa only [hmass'',zero_div,sub_zero] using bound

#print axioms arbitrary_core_upper
end KiwiLean.S0007.Electrical
