import KiwiLean.Wave10_3Mixing
import KiwiLean.Wave10_3Extract

/-! Wave 10.3: turn mixing in a chart into mixing of the actual finite sum. -/
namespace KiwiLean.Wave10_3Frequent

open Finset KiwiLean.Wave10_3Extract KiwiLean.Wave10_3Mixing

section Split
variable {A B C F G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype F]
    [Fintype G] [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
theorem push_sum_normalized (w : A → F → ℝ) (wp : ∀ i, ∑ x, w i x = 1)
    (f : (A → F) → G) :
    (∑ z, pushMass (fun x : A → F => ∏ i, w i (x i)) f z) = 1 := by
  unfold pushMass
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum]
  simp [wp]

/-- The coefficient samples and the vector sum may be over different types. -/
theorem split_vector_push_mass
    (e : B ⊕ C ≃ A) (w : A → F → ℝ) (f : A → F → G) (z : G) :
    pushMass (fun x : A → F => ∏ i, w i (x i)) (fun x => ∑ i, f i (x i)) z =
      conv (pushMass (fun x : B → F => ∏ i, w (e (Sum.inl i)) (x i))
              (fun x => ∑ i, f (e (Sum.inl i)) (x i)))
           (pushMass (fun x : C → F => ∏ i, w (e (Sum.inr i)) (x i))
              (fun x => ∑ i, f (e (Sum.inr i)) (x i))) z := by
  rw [← pushMass_add]
  let E : ((B → F) × (C → F)) ≃ (A → F) :=
    (Equiv.sumArrowEquivProdArrow B C F).symm.trans (Equiv.arrowCongr e (Equiv.refl F))
  unfold pushMass
  rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro t _
  have P := split_samples e w f t.1 t.2
  change (if (∑ i, f i (E t i)) = z then ∏ i, w i (E t i) else 0) = _
  change ((∏ i, w i (E t i)) = _) ∧ ((∑ i, f i (E t i)) = _) at P
  simp only [P.1, P.2]

end Split

section BasisMixing

set_option maxHeartbeats 600000 in
/-- After selecting repeated basis directions, the law of the actual
vector-valued sum is close to uniform. All leftover directions in the span
are allowed and retain their original individual laws. -/
theorem repeated_basis_point_mass {A V I : Type*}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [NeZero p] [AddCommGroup V] [Module (ZMod p) V]
    (v : A → V) (b : Module.Basis I (ZMod p) V) (n : ℕ)
    (e : I × Fin n × Fin (p-1) ↪ A) (he : ∀ i j k, v (e (i,j,k)) = b i)
    (w : A → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η) (z : I → ZMod p) :
    |pushMass (fun x : A → ZMod p => ∏ i, w i (x i))
        (fun x => b.equivFun (∑ i, x i • v i)) z -
        ((p : ℝ)⁻¹) ^ Fintype.card I| ≤
      (Fintype.card I : ℝ) * (1-(p:ℝ)*((1-η)/p)^(p-1))^n := by
  classical
  let F := ZMod p
  let B := I × Fin n × Fin (p-1)
  let C := {a : A // a ∉ Set.range e}
  let : Fintype C := Fintype.ofFinite C
  let E : B ⊕ C ≃ A := splitEmbedding e
  let f (i : A) (t : F) : I → F := b.equivFun (t • v i)
  let U := pushMass (fun x : B → F => ∏ i, w (e i) (x i))
    (fun x => ∑ i, f (e i) (x i))
  let W := pushMass (fun x : C → F => ∏ i, w i.val (x i))
    (fun x : C → F => ∑ i : C, f i.val (x i))
  let R : ℝ := (Fintype.card I : ℝ) * (1-(p:ℝ)*((1-η)/p)^(p-1))^n
  have hh (x : B → F) : (∑ i, f (e i) (x i)) =
      (fun a => ∑ j : Fin n, ∑ k : Fin (p-1), x (a,j,k)) := by
    calc
      _ = b.equivFun (∑ i : B, x i • b i.1) := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        obtain ⟨a,j,k⟩ := i
        simp [f,he a j k]
      _ = _ := basis_block_coordinates b n (p-1) (fun a j k => x (a,j,k))
  have HU (y : I → F) : |U y - ((p:ℝ)⁻¹)^Fintype.card I| ≤ R := by
    let enc : (I → Fin n → Fin (p-1) → F) ≃ (B → F) :=
      { toFun := fun x i => x i.1 i.2.1 i.2.2
        invFun := fun x a j k => x (a,j,k)
        left_inv := fun _ => rfl
        right_inv := fun x => funext (fun ⟨_,_,_⟩ => rfl) }
    unfold U pushMass
    rw [← Equiv.sum_comp enc]
    have K (x : I → Fin n → Fin (p-1) → F) :
        (if (∑ i, f (e i) (enc x i)) = y then ∏ i, w (e i) (enc x i) else 0) =
        if (fun a => ∑ j : Fin n, ∑ k : Fin (p-1), x a j k) = y
        then ∏ a, ∏ j : Fin n, ∏ k, w (e (a,j,k)) (x a j k) else 0 := by
      simp only [hh, Fintype.prod_prod_type, enc, Equiv.coe_fn_mk]
    simp only [K]
    let a0 : A := Classical.choice inferInstance
    let laws (a : I) (j : ℕ) (k : Fin (p-1)) (u : F) : ℝ :=
      if hj : j < n then w (e (a,⟨j,hj⟩,k)) u else w a0 u
    have H := finite_joint_block_mixing p n laws η η1
      (by intro a j k t; unfold laws; split <;> apply wn)
      (by intro a j k; by_cases h : j < n <;> simp [laws,h,wp])
      (by intro a j k t; unfold laws; split <;> apply wa) y
    simpa only [laws,Fin.isLt,dite_eq_left,Fin.eta] using H
  have hcard : (Fintype.card (I → F) : ℝ)⁻¹ = ((p:ℝ)⁻¹)^Fintype.card I := by
    simp [F,ZMod.card,inv_pow]
  have hu : ∑ y : I → F, U y = 1 :=
    push_sum_normalized (fun i : B => w (e i)) (fun i => wp (e i))
      (fun x => ∑ i, f (e i) (x i))
  have hw : ∑ y : I → F, W y = 1 :=
    push_sum_normalized (fun i : C => w i.val) (fun i => wp i.val)
      (fun x : C → F => ∑ i : C, f i.val (x i))
  have hw0 (y : I → F) : 0 ≤ W y := by
    unfold W pushMass
    exact sum_nonneg (fun t _ => by split; exact prod_nonneg (fun i _ => wn i.val _); exact le_rfl)
  have heq : pushMass (fun x : A → F => ∏ i, w i (x i))
        (fun x => b.equivFun (∑ i, x i • v i)) z = conv U W z := by
    simp only [map_sum]
    have hin (i : B) : E (Sum.inl i) = e i := splitEmbedding_inl e i
    have hout (i : C) : E (Sum.inr i) = i.val := splitEmbedding_inr e i
    have H := split_vector_push_mass E w f z
    simp only [hin,hout] at H
    exact H
  rw [heq, ← hcard]
  exact normalized_conv_nonexpansive U W R hu hw hw0 (fun y => by rw [hcard]; exact HU y) z

/-- If all chosen generators occur sufficiently often, a basis using only
these values automatically supplies the blocks required by the mixing bound. -/
theorem frequent_span_point_mass {A V : Type*}
    [Fintype A] [DecidableEq A] [Nonempty A] [Finite V] [DecidableEq V]
    (p : ℕ) [Fact p.Prime] [NeZero p] [AddCommGroup V] [Module (ZMod p) V]
    (T : Set V) (v : A → Submodule.span (ZMod p) T) (n : ℕ)
    (freq : ∀ y : Submodule.span (ZMod p) T, (y : V) ∈ T →
      n*(p-1) ≤ ((univ : Finset A).filter (fun i => v i = y)).card)
    (w : A → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η) :
    ∃ r : ℕ, ∃ b : Module.Basis (Fin r) (ZMod p) (Submodule.span (ZMod p) T),
      (∀ i, (b i : V) ∈ T) ∧ ∀ z : Fin r → ZMod p,
      |pushMass (fun x : A → ZMod p => ∏ i, w i (x i))
          (fun x => b.equivFun (∑ i, x i • v i)) z - ((p:ℝ)⁻¹)^r| ≤
        (r:ℝ) * (1-(p:ℝ)*((1-η)/p)^(p-1))^n := by
  classical
  obtain ⟨r,b,hb⟩ := exists_basis_from_values (F := ZMod p) T
  let be : Fin r ↪ Submodule.span (ZMod p) T := ⟨b,b.injective⟩
  obtain ⟨e,he⟩ := exists_block_embedding v be n (p-1) (fun i => freq (b i) (hb i))
  refine ⟨r,b,hb,fun z => ?_⟩
  simpa only [Fintype.card_fin] using
    (repeated_basis_point_mass p v b n e he w wn wp η η1 wa z)

#print axioms frequent_span_point_mass
#print axioms repeated_basis_point_mass
end BasisMixing
section Conditioning
variable {A B G : Type*} [Fintype A] [Fintype B] [AddCommGroup G] [DecidableEq G]

/-- Summing over the remaining samples sharpens a uniform point-mass bound
by the probability that the remaining sample can possibly be cancelled. -/
theorem conditional_cancellation_bound
    (u : A → ℝ) (w : B → ℝ) (f : A → G) (g : B → G)
    (eligible : B → Prop) [DecidablePred eligible]
    (wn : ∀ b, 0 ≤ w b)
    (hzero : ∀ a b, f a + g b = 0 → eligible b)
    (M : ℝ) (hm : ∀ b, pushMass u f (-g b) ≤ M) :
    (∑ z : A×B, if f z.1 + g z.2 = 0 then u z.1 * w z.2 else 0) ≤
      M * ∑ b, if eligible b then w b else 0 := by
  classical
  rw [Fintype.sum_prod_type, sum_comm, mul_sum]
  apply sum_le_sum
  intro b _
  by_cases hb : eligible b
  · rw [ite_eq_left hb]
    have H (a : A) : (if f a + g b = 0 then u a * w b else 0) =
        (if f a = -g b then u a else 0) * w b := by
      by_cases h : f a = -g b
      · simp [h]
      · have h' : f a + g b ≠ 0 := fun h' => h (eq_neg_iff_add_eq_zero.mpr h')
        simp [h,h']
    simp_rw [H,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hm b) (wn b)
  · have H (a : A) : f a + g b ≠ 0 := fun h => hb (hzero a b h)
    simp [H,hb]

#print axioms conditional_cancellation_bound
end Conditioning
#print axioms split_vector_push_mass
end KiwiLean.Wave10_3Frequent
