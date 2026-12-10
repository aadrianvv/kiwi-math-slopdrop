import KiwiLean.Wave10_3Gamma
import KiwiLean.Wave10_3PermanentLink

/-! Wave 10.3: averaging and the final equidistribution estimate. -/
namespace KiwiLean.Wave10_3Finish
open Filter Finset KiwiLean.Wave10_3Gamma KiwiLean.Wave10_3Failure
  KiwiLean.Wave10_3Projection KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Quadratic
  KiwiLean.Wave10_3CollisionAverage KiwiLean.Wave10_3ActualRecurrence KiwiLean.Wave10_3Spread
open scoped Topology

theorem expectation_abs_le {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F]
    (laws : List (V → F → ℝ)) (hn : ∀ w ∈ laws, ∀ i x, 0 ≤ w i x)
    (φ : Coeff V F → ℝ) :
    |coefficientExpectation laws φ| ≤ coefficientExpectation laws (fun g => |φ g|) := by
  induction laws generalizing φ with
  | nil => exact le_rfl
  | cons w t ih =>
    simp only [coefficientExpectation]
    refine (abs_sum_le_sum_abs _ univ).trans ?_
    apply sum_le_sum
    intro x _
    have H : 0 ≤ ∏ i, w i (x i) := prod_nonneg (fun i _ => hn w (by simp) i (x i))
    rw [abs_mul,abs_of_nonneg H]
    exact mul_le_mul_of_nonneg_left (ih (fun v hv => hn v (List.mem_cons_of_mem _ hv)) _) H

theorem last_two_expectation {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ) [Fact p.Prime] (a b : V → ZMod p → ℝ) (laws : List (V → ZMod p → ℝ)) (z : ZMod p) :
    coefficientExpectation (a::b::laws) (fun g => if g univ = z then 1 else 0) =
      coefficientExpectation laws (fun g => lastTwoMass p g a b z) := by
  classical
  simp only [coefficientExpectation]
  simp_rw [← expectation_mul,← coefficientExpectation_sum]
  simp_rw [← expectation_mul,← coefficientExpectation_sum]
  apply congrArg (coefficientExpectation laws)
  funext g
  unfold lastTwoMass
  apply sum_congr rfl
  intro x _
  congr 1
  apply sum_congr rfl
  intro y _
  rw [mulForms_comm g y x]
  split <;> simp_all

theorem averaged_last_two_error {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : ℕ) [Fact p.Prime] [NeZero p] (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (a b : V → ZMod p → ℝ) (laws : List (V → ZMod p → ℝ))
    (h : Capped η (a::b::laws)) (hlen : laws.length+2 = Fintype.card V)
    (s N : ℕ) (hNs : N*(p-1) ≤ s) (z : ZMod p) :
    |coefficientExpectation (a::b::laws) (fun g => if g univ = z then 1 else 0) - (p:ℝ)⁻¹| ≤
      (p:ℝ)^s * ((1:ℝ)+(Fintype.card V-1:ℕ)*gamma.{u} p η (Fintype.card V-1) 0)/(Fintype.card V:ℝ) +
      (s.choose (N*(p-1)) : ℝ) * η^(s - N*(p-1)) +
      (1-(p:ℝ)*((1-η)/p)^(p-1))^N := by
  classical
  have ht : Capped η laws := fun v hv => h v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have Ha := h a List.mem_cons_self
  have Hb := h b (List.mem_cons_of_mem a List.mem_cons_self)
  rw [last_two_expectation]
  have E : coefficientExpectation laws (fun g => lastTwoMass p g a b z - (p:ℝ)⁻¹) =
      coefficientExpectation laws (fun g => lastTwoMass p g a b z) - (p:ℝ)⁻¹ := by
    simp only [sub_eq_add_neg, expectation_add, coefficientExpectation_const laws (fun v hv => (ht v hv).2.1)]
  rw [← E]
  refine (expectation_abs_le laws (fun v hv => (ht v hv).1) _).trans ?_
  have step (g : Coeff V (ZMod p)) (hom : homogeneous laws.length g) :=
    last_two_rows_error p g (by omega) (by rwa [show Fintype.card V-2 = laws.length by omega])
      s N hNs a b Ha.1 Ha.2.1 Hb.1 Hb.2.1 η ηn η1 Ha.2.2 Hb.2.2 z
  refine (expectation_le_on_homogeneous laws (fun v hv => (ht v hv).1)
    (fun v hv => (ht v hv).2.1) _ _ step).trans ?_
  rw [expectation_add,expectation_add,expectation_mul,
    coefficientExpectation_const laws (fun v hv => (ht v hv).2.1),
    coefficientExpectation_const laws (fun v hv => (ht v hv).2.1)]
  rw [mul_div_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)) le_rfl) le_rfl
  apply expectation_collision_density laws (fun v hv => (ht v hv).2.1)
  intro i j _
  apply mass_le_gamma p η _ 0 _ _ _ (capped_projected ht i j)
  · rw [Fintype.card_subtype_compl]
    simp
  · rw [List.length_map]; omega

theorem top_coefficient_uniform (p : ℕ) [Fact p.Prime] [NeZero p] (hp : 2 < p)
    (h2 : (2 : ZMod p) ≠ 0) (η : ℝ) (η0 : 0 < η) (η1 : η < 1)
    (ε : ℝ) (ε0 : 0 < ε) :
    ∃ B, ∀ n ≥ B, ∀ laws : List (Fin n → ZMod p → ℝ), laws.length = n →
      Capped η laws → ∀ z : ZMod p,
      |coefficientExpectation laws (fun g => if g univ = z then 1 else 0) - (p:ℝ)⁻¹| < ε := by
  let rho : ℝ := 1-(p:ℝ)*((1-η)/p)^(p-1)
  have he : 0 < ε/3 := by linarith
  have H := dot_product_contraction p η0.le η1
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one H.1 H.2)).2 (ε/3) he)
  let M := N*(p-1)
  obtain ⟨s0,hs0⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_spread_bound M η0 η1)).2 (ε/3) he)
  let s := max s0 M
  have hNs : N*(p-1) ≤ s := le_max_right _ _
  have hs : (s.choose M : ℝ)*η^(s-M) < ε/3 := hs0 s (le_max_left _ _)
  have HG : Tendsto (fun n => gamma.{0} p η (n-1) 0) atTop (𝓝 0) := by
    exact (gamma_tendsto_zero p h2 hp η η0.le η1 0).comp (tendsto_sub_atTop_nat 1)
  have HT : Tendsto (fun n : ℕ => (p:ℝ)^s*((1:ℝ)/n + gamma.{0} p η (n-1) 0))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(p:ℝ)^s)).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add HG)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((tendsto_order.mp HT).2 (ε/3) he)
  refine ⟨max B 2,fun n hn laws hlen h z => ?_⟩
  have hn' : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  cases laws with
  | nil => simp at hlen; omega
  | cons a rest =>
    cases rest with
    | nil => simp at hlen; omega
    | cons b laws =>
      have hlen' : laws.length+2 = Fintype.card (Fin n) := by
        simpa only [List.length_cons,Fintype.card_fin] using hlen
      have HB := averaged_last_two_error p η η0.le η1 a b laws h hlen' s N hNs z
      simp only [Fintype.card_fin] at HB
      let g := gamma.{0} p η (n-1) 0
      have g0 : 0 ≤ g := zero_le_gamma p η _ _
      have E : ((1:ℝ)+((n-1:ℕ):ℝ)*g)/(n:ℝ) ≤ 1/(n:ℝ)+g := by
        rw [add_div]
        apply add_le_add le_rfl
        apply (div_le_iff₀ hn0).mpr
        rw [mul_comm g]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) g0
      have T := mul_le_mul_of_nonneg_left E (pow_nonneg (Nat.cast_nonneg p) s)
      rw [← mul_div_assoc] at T
      have Q := hB n ((le_max_left _ _).trans hn)
      have R := hN N le_rfl
      change rho^N < ε/3 at R
      change (p:ℝ)^s * (1/n+g) < ε/3 at Q
      exact HB.trans_lt (by dsimp only [g,rho,M] at T Q R hs ⊢; linarith)

#print axioms top_coefficient_uniform
theorem expectation_ofFn {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F]
    (n : ℕ) (w : Fin n → V → F → ℝ) (φ : Coeff V F → ℝ) :
    coefficientExpectation (List.ofFn w) φ =
      ∑ x : Fin n → V → F, (∏ j, ∏ i, w j i (x j i)) * φ (rowProduct (List.ofFn x)) := by
  classical
  induction n generalizing φ with
  | zero => simp [coefficientExpectation,rowProduct]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => V → F)
    rw [List.ofFn_succ,coefficientExpectation]
    conv_rhs => rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    have H0 : e (x,y) 0 = x := by simp [e,Fin.consEquiv]
    have Hs (j : Fin n) : e (x,y) j.succ = y j := by simp [e,Fin.consEquiv]
    change (∏ i, w 0 i (x i)) * ((∏ j : Fin n, ∏ i, w j.succ i (y j i)) *
      φ (mulForm (rowProduct (List.ofFn y)) x)) = _
    rw [Fin.prod_univ_succ,List.ofFn_succ]
    simp only [H0,Hs,rowProduct,mul_assoc]

/-- Probability mass of mathlib's permanent under independent per-entry
laws. The sample is indexed column-first; the matrix entry is x j i. -/
noncomputable def permanentMass (p : ℕ) [Fact p.Prime] (n : ℕ)
    (w : Fin n → Fin n → ZMod p → ℝ) (z : ZMod p) : ℝ :=
    ∑ x : Fin n → Fin n → ZMod p,
      if (Matrix.of (fun i j => x j i)).permanent = z
      then ∏ j, ∏ i, w j i (x j i) else 0

/-- Uniform asymptotic distribution for independent entries with a fixed
common atom cap, over every fixed odd prime field. -/
theorem permanent_mass_uniform (p : ℕ) [Fact p.Prime] [NeZero p] (hp : 2 < p)
    (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ B, ∀ n ≥ B, ∀ w : Fin n → Fin n → ZMod p → ℝ,
      (∀ j i x, 0 ≤ w j i x) → (∀ j i, ∑ x, w j i x = 1) → (∀ j i x, w j i x ≤ η) →
      ∀ z, |permanentMass p n w z - (p:ℝ)⁻¹| < ε := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    change ((2:ℕ) : ZMod p) = 0 at h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  obtain ⟨B,hB⟩ := top_coefficient_uniform p hp h2 η η0 η1 ε ε0
  refine ⟨B,fun n hn w wn wp wa z => ?_⟩
  have Hcap : Capped η (List.ofFn w) := by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨wn j,wp j,wa j⟩
  have H := hB n hn (List.ofFn w) (List.length_ofFn) Hcap z
  rw [expectation_ofFn] at H
  have E : permanentMass p n w z =
      ∑ x : Fin n → Fin n → ZMod p, (∏ j, ∏ i, w j i (x j i)) *
        (if rowProduct (List.ofFn x) univ = z then 1 else 0) := by
    unfold permanentMass
    apply sum_congr rfl
    intro x _
    rw [show rowProduct (List.ofFn x) univ = (Matrix.of (fun i j => x j i)).permanent from
      KiwiLean.Wave10_3PermanentLink.rowProduct_top_eq_permanent _]
    split <;> simp
  rwa [E]

#print axioms permanent_mass_uniform
#print axioms averaged_last_two_error
end KiwiLean.Wave10_3Finish
