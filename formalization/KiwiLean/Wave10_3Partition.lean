import KiwiLean.Wave10_3OneRow
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import KiwiLean.Wave10_3Spread
import KiwiLean.Wave10_3Outside
import KiwiLean.Wave10_3Extract
import Mathlib.LinearAlgebra.Dimension.Free

/-! Wave 10.3: exact probabilistic split of coordinates into frequent and rare. -/
namespace KiwiLean.Wave10_3Partition
open Finset KiwiLean.Wave10_3Extract KiwiLean.Wave10_3Mixing
  KiwiLean.Wave10_3Outside KiwiLean.Wave10_3Frequent

section Split
variable {I A B F V : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype F] [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]

/-- Reindex the original product law; the event is exactly that the two
partial sums cancel. -/
theorem split_vanishing_mass (e : A ⊕ B ≃ I) (v : I → V) (w : I → F → ℝ) :
    (∑ x : I → F, if (∑ i, x i • v i) = 0 then ∏ i, w i (x i) else 0) =
      ∑ z : (A → F) × (B → F),
        if (∑ i, z.1 i • v (e (Sum.inl i))) + (∑ j, z.2 j • v (e (Sum.inr j))) = 0
        then (∏ i, w (e (Sum.inl i)) (z.1 i)) * ∏ j, w (e (Sum.inr j)) (z.2 j)
        else 0 := by
  let E : ((A → F) × (B → F)) ≃ (I → F) :=
    (Equiv.sumArrowEquivProdArrow A B F).symm.trans (Equiv.arrowCongr e (Equiv.refl F))
  rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro t _
  have P := split_samples e w (fun i (x : F) => x • v i) t.1 t.2
  change (if (∑ i, E t i • v i) = 0 then ∏ i, w i (E t i) else 0) = _
  change ((∏ i, w i (E t i)) = _) ∧ ((∑ i, E t i • v i) = _) at P
  simp only [P.1,P.2]

/-- For a concrete partition of the row, the full zero probability obeys
both point-mass estimates. A single outside rare direction is enough for
the stronger one. -/
theorem partition_vanishing_bound (e : A ⊕ B ≃ I) (v : I → V) (w : I → F → ℝ)
    (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η)
    (W : Submodule F V) (vW : A → W) (hv : ∀ i, (vW i : V) = v (e (Sum.inl i)))
    (M : ℝ) (M0 : 0 ≤ M)
    (hM : ∀ z : W, pushMass (fun x : A → F => ∏ i, w (e (Sum.inl i)) (x i))
      (fun x => ∑ i, x i • vW i) z ≤ M) :
    let P := ∑ x : I → F, if (∑ i, x i • v i) = 0 then ∏ i, w i (x i) else 0
    P ≤ M ∧ (∀ j : B, v (e (Sum.inr j)) ∉ W → P ≤ M*η) := by
  classical
  let u (x : A → F) := ∏ i, w (e (Sum.inl i)) (x i)
  let f (x : A → F) : W := ∑ i, x i • vW i
  let wB (j : B) := w (e (Sum.inr j))
  let vB (j : B) := v (e (Sum.inr j))
  have hf (x : A → F) : (f x : V) = ∑ i, x i • v (e (Sum.inl i)) := by
    change W.subtype (∑ i, x i • vW i) = _
    simp [map_sum,hv]
  have hnb : ∀ x : B → F, 0 ≤ ∏ i, wB i (x i) :=
    fun x => prod_nonneg (fun i _ => wn (e (Sum.inr i)) (x i))
  have hpb : ∑ x : B → F, ∏ i, wB i (x i) = 1 := by
    simpa only [wB,wp,prod_const_one] using (Fintype.prod_sum (f:=wB)).symm
  dsimp only
  rw [split_vanishing_mass e v w]
  simp_rw [← hf]
  constructor
  · exact arbitrary_shift_mixing_bound W u f (fun x : B → F => ∏ i, wB i (x i))
      (fun x => ∑ i, x i • vB i) hnb hpb M M0 hM
  · intro j hj
    exact outside_span_mixing_bound W vB j hj u f wB
      (fun i => wn (e (Sum.inr i))) (fun i => wp (e (Sum.inr i)))
      η ηn (fun i => wa (e (Sum.inr i))) M M0 hM

#print axioms partition_vanishing_bound
#print axioms split_vanishing_mass
end Split

section Chart
variable {A V : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Finite V] [DecidableEq V]

/-- Remove the basis chart from the mixing statement, keeping the exact
uniform mass and the dimension-dependent error. -/
theorem frequent_span_mass_invariant
    (p : ℕ) [Fact p.Prime] [NeZero p] [AddCommGroup V] [Module (ZMod p) V]
    (T : Set V) (v : A → Submodule.span (ZMod p) T) (n : ℕ)
    (freq : ∀ y : Submodule.span (ZMod p) T, (y : V) ∈ T →
      n*(p-1) ≤ ((univ : Finset A).filter (fun i => v i = y)).card)
    (w : A → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η)
    (z : Submodule.span (ZMod p) T) :
    |pushMass (fun x : A → ZMod p => ∏ i, w i (x i))
        (fun x => ∑ i, x i • v i) z -
        ((p:ℝ)⁻¹)^Module.finrank (ZMod p) (Submodule.span (ZMod p) T)| ≤
      (Module.finrank (ZMod p) (Submodule.span (ZMod p) T) : ℝ) *
        (1-(p:ℝ)*((1-η)/p)^(p-1))^n := by
  classical
  obtain ⟨r,b,_,H⟩ := frequent_span_point_mass p T v n freq w wn wp η η1 wa
  have E : pushMass (fun x : A → ZMod p => ∏ i, w i (x i))
      (fun x => b.equivFun (∑ i, x i • v i)) (b.equivFun z) =
        pushMass (fun x : A → ZMod p => ∏ i, w i (x i)) (fun x => ∑ i, x i • v i) z := by
    unfold pushMass
    apply sum_congr rfl
    intro x _
    simp only [b.equivFun.injective.eq_iff]
  have hr : Module.finrank (ZMod p) (Submodule.span (ZMod p) T) = r := by
    rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
  rw [hr]
  simpa only [E] using H (b.equivFun z)

#print axioms frequent_span_mass_invariant
end Chart
section Actual
variable {I V : Type*} [Fintype I] [DecidableEq I] [Finite V] [DecidableEq V]

def frequentValues (v : I → V) (K : ℕ) : Set V :=
  {y | K ≤ ((univ : Finset I).filter (fun i => v i = y)).card}

instance (v : I → V) (K : ℕ) : DecidablePred (· ∈ frequentValues v K) :=
  fun y => inferInstanceAs (Decidable (K ≤ ((univ : Finset I).filter (fun i => v i = y)).card))

omit [DecidableEq I] [Finite V] in
/-- Every occurrence of a frequent value survives when restricting the
index set to frequent coordinates. -/
theorem frequent_count_restrict (v : I → V) (K : ℕ) (y : V)
    (hy : y ∈ frequentValues v K) :
    K ≤ ((univ : Finset {i : I // v i ∈ frequentValues v K}).filter (fun i => v i.val = y)).card := by
  let e : {i : I // v i ∈ frequentValues v K} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let S := (univ : Finset {i : I // v i ∈ frequentValues v K}).filter (fun i => v i.val = y)
  have he : S.map e = (univ : Finset I).filter (fun i => v i = y) := by
    ext x
    simp only [S,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,he⟩
      change i.val = x at he
      simpa only [he] using hi
    · intro hx
      exact ⟨⟨x,hx ▸ hy⟩,hx,rfl⟩
  have H := hy
  change K ≤ ((univ : Finset I).filter (fun i => v i = y)).card at H
  rwa [← he,card_map] at H

/-- Apply finite mixing to the split selected by the actual multiplicity
threshold. This estimate uses no abstract choice of frequent coordinates
in its hypotheses. -/
theorem frequent_rare_vanishing (p : ℕ) [Fact p.Prime] [NeZero p]
    [AddCommGroup V] [Module (ZMod p) V] (v : I → V) (n : ℕ)
    (w : I → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η)
    (hfreq : ∃ i, v i ∈ frequentValues v (n*(p-1))) :
    let T := frequentValues v (n*(p-1))
    let W := Submodule.span (ZMod p) T
    let d := Module.finrank (ZMod p) W
    let M := ((p:ℝ)⁻¹)^d + (d:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^n
    let P := ∑ x : I → ZMod p, if (∑ i, x i • v i) = 0 then ∏ i, w i (x i) else 0
    P ≤ M ∧ (∀ j : I, v j ∉ W → P ≤ M*η) := by
  classical
  dsimp only
  let T := frequentValues v (n*(p-1))
  let W := Submodule.span (ZMod p) T
  let A := {i : I // v i ∈ T}
  let B := {i : I // v i ∉ T}
  let e : A ⊕ B ≃ I := Equiv.sumCompl (fun i => v i ∈ T)
  let vW (i : A) : W := ⟨v i.val,Submodule.subset_span i.property⟩
  let d := Module.finrank (ZMod p) W
  let M := ((p:ℝ)⁻¹)^d + (d:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^n
  have : Nonempty A := by obtain ⟨a,ha⟩ := hfreq; exact ⟨⟨a,ha⟩⟩
  have hM0 : 0 ≤ M := by
    have H := KiwiLean.Wave10_3Spread.dot_product_contraction p ηn η1
    exact add_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)
      (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg H.1 _))
  have hfre (z : W) (hz : z.val ∈ T) :
      n*(p-1) ≤ ((univ : Finset A).filter (fun a => vW a = z)).card := by
    have H := frequent_count_restrict v (n*(p-1)) z.val hz
    simpa only [Subtype.ext_iff] using H
  have H (z : W) := frequent_span_mass_invariant p T vW n hfre
      (fun a => w a.val) (fun a => wn a.val) (fun a => wp a.val)
      η η1 (fun a => wa a.val) z
  have hM (z : W) : pushMass (fun x : A → ZMod p => ∏ i, w (e (Sum.inl i)) (x i))
      (fun x => ∑ i, x i • vW i) z ≤ M := by
    have hh := (abs_le.mp (H z)).2
    change pushMass (fun x : A → ZMod p => ∏ i, w i.val (x i))
          (fun x => ∑ i, x i • vW i) z - ((p:ℝ)⁻¹)^d ≤
      (d:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^n at hh
    change pushMass (fun x : A → ZMod p => ∏ i, w i.val (x i))
          (fun x => ∑ i, x i • vW i) z ≤ M
    exact (sub_le_iff_le_add.mp hh).trans_eq (add_comm _ _)
  have Q := partition_vanishing_bound e v w wn wp η ηn wa W vW (fun _ => rfl) M hM0 hM
  refine ⟨Q.1,fun j hj => ?_⟩
  have hj' : v j ∉ T := fun h => hj (Submodule.subset_span h)
  exact Q.2 ⟨j,hj'⟩ hj

#print axioms frequent_rare_vanishing
end Actual
section Lift
open KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Quadratic KiwiLean.Wave10_3OneRow

variable {V F I : Type*} [Fintype V] [DecidableEq V] [Field F] [AddCommGroup I] [Module F I]

/-- A chart of a subspace of the row image lifts linearly to genuine row
coefficients. The quadratic expression does not depend on the chosen lift. -/
theorem exists_mulForm_chart (g : Coeff V F) (W : Submodule F (Coeff V F))
    (hW : W ≤ Submodule.span F (Set.range (mulVar g))) (B : I ≃ₗ[F] W) :
    ∃ L : I →ₗ[F] (V → F), ∀ x, mulForm g (L x) = (B x : Coeff V F) := by
  let m := mulFormMapRight g
  have hm : LinearMap.range m.rangeRestrict = ⊤ := LinearMap.range_eq_top.mpr m.surjective_rangeRestrict
  obtain ⟨s,hs⟩ := m.rangeRestrict.exists_rightInverse_of_surjective hm
  have hW' : W ≤ m.range := by simpa only [m,mulForm_range_eq_span] using hW
  let L : I →ₗ[F] (V → F) := s.comp ((Submodule.inclusion hW').comp B.toLinearMap)
  refine ⟨L,fun x => ?_⟩
  let y : m.range := Submodule.inclusion hW' (B x)
  have he : m.rangeRestrict (s y) = y := by
    exact LinearMap.congr_fun hs y
  exact congrArg Subtype.val he

#print axioms exists_mulForm_chart
end Lift
section Counts
open KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Quadratic KiwiLean.Wave10_3Spread
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every retained coefficient value is a root of the chart quadratic. Thus
the quadratic zero-count, not the full ambient cardinality, controls
ordered collisions in the nonzero-quadratic branch. -/
theorem chart_collision_counts (p : ℕ) [Fact p.Prime] [NeZero p]
    (g : Coeff V (ZMod p)) (T S : Finset V) (r : ℕ)
    (W : Submodule (ZMod p) (Coeff V (ZMod p)))
    (B : (Fin r → ZMod p) ≃ₗ[ZMod p] W)
    (L : (Fin r → ZMod p) →ₗ[ZMod p] (V → ZMod p))
    (hL : ∀ x, mulForm g (L x) = (B x : Coeff V (ZMod p)))
    (hS : ∀ i ∈ S, mulVar g i ∈ W) :
    S.card ^ 2 ≤ p^r * coefficientCollisionCount g ∧
    ((∃ x, mulForm (mulForm g (L x)) (L x) T ≠ 0) →
      S.card ^ 2 * p ≤ 2*p^r * coefficientCollisionCount g) := by
  classical
  let v (i : V) := mulVar g i
  let c (x : Fin r → ZMod p) : Coeff V (ZMod p) := (B x : Coeff V (ZMod p))
  have card : Fintype.card (Fin r → ZMod p) = p^r := by simp [ZMod.card]
  have HC : ((univ : Finset (V×V)).filter (fun z => v z.1 = v z.2)).card =
      coefficientCollisionCount g := by
    unfold coefficientCollisionCount
    congr 1
    ext z
    simp [v]
  constructor
  · have H := multiplicity_collision_bound v S (univ.image c) (by
      intro i hi
      let x := B.symm ⟨v i,hS i hi⟩
      exact mem_image.mpr ⟨x,mem_univ _,congrArg Subtype.val (B.apply_symm_apply _)⟩)
    rw [HC] at H
    have Hc : (univ.image c).card ≤ p^r := (card_image_le (s:=univ) (f:=c)).trans_eq (card_univ.trans card)
    exact H.trans (Nat.mul_le_mul_right _ Hc)
  · intro hn
    let Z := univ.filter (fun x : Fin r → ZMod p => mulForm (mulForm g (L x)) (L x) T = 0)
    have H := multiplicity_collision_bound v S (Z.image c) (by
      intro i hi
      let x := B.symm ⟨v i,hS i hi⟩
      have hx : c x = v i := congrArg Subtype.val (B.apply_symm_apply _)
      have h : mulForm g (L x) = mulForm g (Pi.single i (1:ZMod p)) := by
        rw [hL,mulForm_single]
        exact hx
      have hz : x ∈ Z := by
        apply mem_filter.mpr
        exact ⟨mem_univ _, by
          rw [square_factors_through_image g h, ← squareCoeffBilin_apply]
          exact squareCoeff_single_zero g T i⟩
      exact mem_image.mpr ⟨x,hz,hx⟩)
    rw [HC] at H
    have Hc : (Z.image c).card ≤ Z.card := card_image_le
    have H' := H.trans (Nat.mul_le_mul_right (coefficientCollisionCount g) Hc)
    have hz : Z.card*p ≤ 2*p^r := squareCoeff_chart_zero_count p g T L hn
    calc
      _ ≤ (Z.card * coefficientCollisionCount g) * p := Nat.mul_le_mul_right p H'
      _ = (Z.card * p) * coefficientCollisionCount g := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hz

/-- If the chart quadratic vanishes identically, a genuine outside
coefficient direction exists. Two fresh variables certify the witness. -/
theorem exists_outside_of_chart_zero (p : ℕ) [Fact p.Prime] [NeZero p]
    (g : Coeff V (ZMod p)) (S : Finset V) (hg : g S ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) {i j : V} (hne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (r : ℕ) (W : Submodule (ZMod p) (Coeff V (ZMod p)))
    (B : (Fin r → ZMod p) ≃ₗ[ZMod p] W)
    (L : (Fin r → ZMod p) →ₗ[ZMod p] (V → ZMod p))
    (hL : ∀ x, mulForm g (L x) = (B x : Coeff V (ZMod p)))
    (hzero : ∀ x, mulForm (mulForm g (L x)) (L x) (insert i (insert j S)) = 0) :
    ∃ k, mulVar g k ∉ W := by
  classical
  by_contra! h
  let a : V → ZMod p := Pi.single i 1 + Pi.single j 1
  have ha : mulForm g a ∈ W := by
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (h k))
  let x := B.symm ⟨mulForm g a,ha⟩
  have hx : mulForm g (L x) = mulForm g a := by
    rw [hL]
    exact congrArg Subtype.val (B.apply_symm_apply _)
  obtain ⟨y,hy⟩ := squareCoeff_chart_nonzero_of_fresh_pair g S hg h2 hne hi hj L ⟨x,hx⟩
  exact hy (hzero y)

#print axioms exists_outside_of_chart_zero
/-- The full low-rank one-row estimate in terms of actual frequent
coordinates and actual ordered collision count. Dividing by the square of
the retained mass converts it to the normalized collision recurrence. -/
theorem one_row_frequent_collision (p : ℕ) [Fact p.Prime] [NeZero p]
    (g : Coeff V (ZMod p)) (S0 : Finset V) (hg : g S0 ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) {i j : V} (hne : i ≠ j) (hi : i ∉ S0) (hj : j ∉ S0)
    (n : ℕ) (hn : 0 < n) (w : V → ZMod p → ℝ)
    (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η)
    (hfreq : ∃ k, mulVar g k ∈ frequentValues (mulVar g) (n*(p-1))) :
    let T := frequentValues (mulVar g) (n*(p-1))
    let S := (univ : Finset V).filter (fun k => mulVar g k ∈ T)
    let d := Module.finrank (ZMod p) (Submodule.span (ZMod p) T)
    (∑ x : V → ZMod p, if mulForm g x = 0 then ∏ i, w i (x i) else 0) ≤
      max (2/(p:ℝ)) η * (coefficientCollisionCount g : ℝ) / (S.card : ℝ)^2 +
      (d:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^n := by
  classical
  dsimp only
  let T := frequentValues (mulVar g) (n*(p-1))
  let S := (univ : Finset V).filter (fun k => mulVar g k ∈ T)
  let W := Submodule.span (ZMod p) T
  let d := Module.finrank (ZMod p) W
  let err : ℝ := (d:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^n
  let C : ℝ := coefficientCollisionCount g
  let P := ∑ x : V → ZMod p, if mulForm g x = 0 then ∏ i, w i (x i) else 0
  change P ≤ max (2/(p:ℝ)) η * C / (S.card : ℝ)^2 + err
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hW : W ≤ Submodule.span (ZMod p) (Set.range (mulVar g)) := by
    apply Submodule.span_mono
    intro y hy
    change n*(p-1) ≤ _ at hy
    obtain ⟨k,hk⟩ := card_pos.mp ((Nat.mul_pos hn hp1).trans_le hy)
    exact ⟨k,(mem_filter.mp hk).2⟩
  let b := Module.finBasis (ZMod p) W
  obtain ⟨L,hL⟩ := exists_mulForm_chart g W hW b.equivFun.symm
  have HS (k : V) (hk : k ∈ S) : mulVar g k ∈ W :=
    Submodule.subset_span (mem_filter.mp hk).2
  have counts := chart_collision_counts p g (insert i (insert j S0)) S d W b.equivFun.symm L hL HS
  have PV := frequent_rare_vanishing p (mulVar g) n w wn wp η ηn η1 wa hfreq
  change P ≤ ((p:ℝ)⁻¹)^d + err ∧
    (∀ k : V, mulVar g k ∉ W → P ≤ (((p:ℝ)⁻¹)^d + err)*η) at PV
  have hS : 0 < (S.card : ℝ)^2 := by
    obtain ⟨k,hk⟩ := hfreq
    exact pow_pos (by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)) _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have he : 0 ≤ err := mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (dot_product_contraction p ηn η1).1 _)
  have heq : ((p:ℝ)⁻¹)^d * (p:ℝ)^d = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
  by_cases q : ∃ x, mulForm (mulForm g (L x)) (L x) (insert i (insert j S0)) ≠ 0
  · have H : (S.card : ℝ)^2 * (p:ℝ) ≤ 2*(p:ℝ)^d*C := by dsimp [C]; exact_mod_cast counts.2 q
    have H' := mul_le_mul_of_nonneg_left H (pow_nonneg (inv_nonneg.mpr hp.le) d)
    have Hsum : ((p:ℝ)⁻¹)^d * (2*(p:ℝ)^d*C) = 2*C := by
      calc
        _ = 2*C*(((p:ℝ)⁻¹)^d*(p:ℝ)^d) := by ring
        _ = _ := by rw [heq,mul_one]
    rw [Hsum] at H'
    have hU : ((p:ℝ)⁻¹)^d ≤ (2/(p:ℝ))*C/(S.card : ℝ)^2 := by
      apply (le_div_iff₀ hS).mpr
      rw [show (2/(p:ℝ))*C = (2*C)/(p:ℝ) by ring]
      exact (le_div_iff₀ hp).mpr (by simpa [mul_assoc] using H')
    exact PV.1.trans (add_le_add (hU.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC) hS.le)) le_rfl)
  · have H : (S.card : ℝ)^2 ≤ (p:ℝ)^d*C := by dsimp [C]; exact_mod_cast counts.1
    have H' := mul_le_mul_of_nonneg_left H (pow_nonneg (inv_nonneg.mpr hp.le) d)
    rw [← mul_assoc,heq,one_mul] at H'
    have hU : ((p:ℝ)⁻¹)^d ≤ C/(S.card : ℝ)^2 := (le_div_iff₀ hS).mpr H'
    obtain ⟨k,hk⟩ := exists_outside_of_chart_zero p g S0 hg h2 hne hi hj d W b.equivFun.symm L hL
      (fun x => not_ne_iff.mp (fun h => q ⟨x,h⟩))
    refine (PV.2 k hk).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right he η1.le)
    calc
      _ ≤ C/(S.card : ℝ)^2 * η := mul_le_mul_of_nonneg_right hU ηn
      _ = η*C/(S.card : ℝ)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hC) hS.le

#print axioms one_row_frequent_collision
#print axioms chart_collision_counts
end Counts
end KiwiLean.Wave10_3Partition
