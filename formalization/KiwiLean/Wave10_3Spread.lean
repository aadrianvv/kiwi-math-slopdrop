import KiwiLean.Wave10_3Atoms
import KiwiLean.Wave10_3Mixing
import Mathlib.Algebra.GroupWithZero.Equiv
import KiwiLean.Wave10_3Extract
import KiwiLean.Wave10_3SquareZero
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Wave 10.3: if the coefficient matrix of the last bilinear form has rank
at least `s`, an independent atom-capped input row makes its output sparse
with mass at most `(s.choose M) * η^(s-M)`. -/
namespace KiwiLean.Wave10_3Spread

open Finset
open scoped BigOperators
open KiwiLean.Wave10_3Atoms

section Pivots

variable {F I V : Type*} [Field F] [Fintype I] [AddCommGroup V] [Module F V]

/-- A spanning subfamily of the original labels, with no arbitrary new vectors. -/
theorem exists_pivot_set (v : I → V) :
    ∃ S : Finset I, LinearIndepOn F v (S : Set I) ∧
      S.card = Module.finrank F (Submodule.span F (Set.range v)) := by
  classical
  obtain ⟨b, -, -, hbspan, hbli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F v) (Set.empty_subset Set.univ)
  let S := b.toFinset
  have hb : (S : Set I) = b := by simp [S]
  have hspan : Submodule.span F (v '' b) = Submodule.span F (Set.range v) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    apply Submodule.span_le.mpr
    simpa using hbspan
  have hrange : Set.range (fun i : S => v i.val) = v '' b := by
    rw [← hb]
    ext x
    simp [Set.mem_image, Set.mem_range]
  have li : LinearIndepOn F v (S : Set I) := hb ▸ hbli
  have hcard := (linearIndependent_iff_card_eq_finrank_span.mp li)
  change Fintype.card S = Module.finrank F (Submodule.span F (Set.range (fun i : S => v i.val))) at hcard
  rw [Fintype.card_coe, hrange, hspan] at hcard
  exact ⟨S, li, hcard⟩

end Pivots

section Spread

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The probability that a fixed independent set of output rows all vanish. -/
theorem independent_rows_zero_mass (A : Matrix J I F) (T : Finset J)
    (li : LinearIndepOn F A.row (T : Set J))
    (w : I → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η) :
    (∑ x : I → F, if (∀ j ∈ T, (A.mulVec x) j = 0) then ∏ i, w i (x i) else 0)
      ≤ η^T.card := by
  classical
  let B : Matrix T I F := A.submatrix Subtype.val id
  have liB : LinearIndependent F B.row := li
  obtain ⟨S, liS, hc⟩ := exists_pivot_set (F := F) B.col
  rw [← Matrix.rank_eq_finrank_span_cols, liB.rank_matrix, Fintype.card_coe] at hc
  rw [← hc]
  refine (le_of_eq ?_).trans (linear_zero_upper_bound S B.col liS w wn wp η ηn wa)
  apply sum_congr rfl
  intro x _
  suffices E : (∀ j ∈ T, (A.mulVec x) j = 0) ↔ (∑ i, x i • B.col i) = 0 by
    simp only [E]
  rw [funext_iff]
  constructor
  · intro h j
    simpa [B, Matrix.col, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h j.val j.property
  · intro h j hj
    simpa [B, Matrix.col, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h ⟨j,hj⟩

/-- An output of weight at most `M` contains a vanishing subset of size
`s-M` among any `s` independent rows. The union over these subsets yields
a bound uniform over all atom-capped product laws. -/
theorem rank_spread_mass (A : Matrix J I F) (s M : ℕ) (hM : M ≤ s) (hr : s ≤ A.rank)
    (w : I → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η) :
    (∑ x : I → F, if (univ.filter (fun j => (A.mulVec x) j ≠ 0)).card ≤ M
      then ∏ i, w i (x i) else 0) ≤ (s.choose M : ℝ) * η^(s-M) := by
  classical
  obtain ⟨S, liS, hc⟩ := exists_pivot_set (F := F) A.row
  rw [← Matrix.rank_eq_finrank_span_row] at hc
  obtain ⟨R, hRS, hR⟩ := Finset.exists_subset_card_eq (s := S) (n := s) (hc.symm ▸ hr)
  let C := R.powersetCard (s-M)
  let μ (x : I → F) := ∏ i, w i (x i)
  have μn (x : I → F) : 0 ≤ μ x := prod_nonneg (fun _ _ => wn _ _)
  have small (x : I → F) (hx : (univ.filter (fun j => (A.mulVec x) j ≠ 0)).card ≤ M) :
      ∃ T ∈ C, ∀ j ∈ T, (A.mulVec x) j = 0 := by
    let Z := R.filter (fun j => (A.mulVec x) j = 0)
    have hZ : s-M ≤ Z.card := by
      have hN : (R.filter (fun j => (A.mulVec x) j ≠ 0)).card ≤ M :=
        (card_le_card (filter_subset_filter _ (subset_univ R))).trans hx
      have hsum := card_filter_add_card_filter_not (s := R) (fun j => (A.mulVec x) j = 0)
      change Z.card + (R.filter (fun j => (A.mulVec x) j ≠ 0)).card = R.card at hsum
      omega
    obtain ⟨T, hTZ, hT⟩ := Finset.exists_subset_card_eq hZ
    refine ⟨T, mem_powersetCard.mpr ⟨hTZ.trans (filter_subset _ _),hT⟩, ?_⟩
    exact fun j hj => (mem_filter.mp (hTZ hj)).2
  calc
    _ ≤ ∑ x : I → F, ∑ T ∈ C, if (∀ j ∈ T, (A.mulVec x) j = 0) then μ x else 0 := by
      apply sum_le_sum
      intro x _
      have hnon (T : Finset J) :
          0 ≤ (if (∀ j ∈ T, (A.mulVec x) j = 0) then μ x else 0) := by
        split <;> simp [μn]
      split
      · rename_i hx
        obtain ⟨T,hTC,hzero⟩ := small x hx
        change μ x ≤ _
        calc
          _ = (if (∀ j ∈ T, (A.mulVec x) j = 0) then μ x else 0) :=
            (ite_eq_left hzero).symm
          _ ≤ _ := single_le_sum
            (f := fun U => if (∀ j ∈ U, (A.mulVec x) j = 0) then μ x else 0)
            (fun U _ => hnon U) hTC
      · exact sum_nonneg (fun U _ => hnon U)
    _ = ∑ T ∈ C, ∑ x : I → F, if (∀ j ∈ T, (A.mulVec x) j = 0) then μ x else 0 :=
      sum_comm
    _ ≤ ∑ _T ∈ C, η^(s-M) := by
      apply sum_le_sum
      intro T hTC
      obtain ⟨hTR,hT⟩ := mem_powersetCard.mp hTC
      rw [← hT]
      exact independent_rows_zero_mass A T (liS.mono (hTR.trans hRS)) w wn wp η ηn wa
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [C,card_powersetCard,hR,Nat.choose_symm hM]

#print axioms exists_pivot_set
#print axioms independent_rows_zero_mass
#print axioms rank_spread_mass

end Spread

section Limit

open Filter

/-- At every fixed support threshold the bound vanishes as the rank grows. -/
theorem tendsto_spread_bound (M : ℕ) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    Tendsto (fun s : ℕ => (s.choose M : ℝ) * η^(s-M)) atTop (nhds 0) := by
  have H := (tendsto_pow_const_mul_const_pow_of_lt_one M h0.le h1).const_mul ((η^M)⁻¹)
  have H' : Tendsto (fun s : ℕ => (η^M)⁻¹ * ((s : ℝ)^M * η^s)) atTop (nhds 0) := by
    simpa only [mul_zero] using H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H' ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop M] with n hn
    rw [pow_sub₀ η h0.ne' hn]
    have hn' : (n.choose M : ℝ) ≤ (n : ℝ)^M := by exact_mod_cast Nat.choose_le_pow n M
    calc
      _ = (η^M)⁻¹ * ((n.choose M : ℝ) * η^n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hn' (pow_nonneg h0.le _))
        (inv_nonneg.mpr (pow_nonneg h0.le _))

#print axioms tendsto_spread_bound

end Limit

section Coefficients

open KiwiLean.Wave10_3SquareZero
open Submodule

variable {F V : Type*} [Field F] [Fintype V] [DecidableEq V]

/-- Row `j` governs the top coefficient after the last choice of variable
`x_j`; column `i` is the part contributed by the penultimate choice `x_i`. -/
def coefficientMatrix (g : Coeff V F) : Matrix V V F :=
  fun j i => mulVar g i (univ.erase j)

theorem top_coeff_bilinear (g : Coeff V F) (x y : V → F) :
    mulForm (mulForm g x) y univ = ∑ j, y j * (coefficientMatrix g).mulVec x j := by
  simp [mulForm, mulVar, Finset.sum_apply, coefficientMatrix, Matrix.mulVec, dotProduct, mul_comm]

private def evaluateCoSingleton : Coeff V F →ₗ[F] (V → F) where
  toFun g j := g (univ.erase j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The nondegenerate top pairing: homogeneous degree-`n-1` arrays are
determined by their coefficients on the complements of singletons. Therefore
the matrix rank is the dimension of the span of the (x_iG) vectors. -/
theorem coefficientMatrix_rank (g : Coeff V F) (hn : 2 ≤ Fintype.card V)
    (hg : ∀ S : Finset V, S.card ≠ Fintype.card V - 2 → g S = 0) :
    (coefficientMatrix g).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => mulVar g i)) := by
  classical
  let U := Submodule.span F (Set.range fun i => mulVar g i)
  let e : Coeff V F →ₗ[F] (V → F) := evaluateCoSingleton
  have hz (q : Coeff V F) (hq : q ∈ U) (T : Finset V)
      (hT : T.card ≠ Fintype.card V - 1) : q T = 0 := by
    refine Submodule.span_induction (p := fun a _ => a T = 0) ?_ (by rfl) ?_ ?_ hq
    · rintro _ ⟨i,rfl⟩
      change mulVar g i T = 0
      by_cases hi : i ∈ T
      · rw [mulVar,ite_eq_left hi]
        apply hg
        rw [card_erase_of_mem hi]
        have h := Finset.card_pos.mpr ⟨i,hi⟩
        omega
      · simp [mulVar, hi]
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro a b _ hb
      simp [hb]
  let L : U →ₗ[F] (V → F) := e.comp U.subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    apply Subtype.ext
    funext T
    change q.val T = 0
    by_cases hT : T.card = Fintype.card V - 1
    · have hTU : T ⊂ (univ : Finset V) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ T, ?_⟩
        intro h
        rw [h,card_univ] at hT
        omega
      obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset hTU
      have hTE : T = (univ : Finset V).erase j := by
        apply eq_of_subset_of_card_le
        · intro i hi
          exact mem_erase.mpr ⟨fun h => hj (h ▸ hi), mem_univ i⟩
        · rw [card_erase_of_mem (mem_univ j),card_univ,hT]
      exact hTE.symm ▸ congrFun hq j
    · exact hz q.val q.property T hT
  have hR : L.range = Submodule.span F (Set.range (coefficientMatrix g).col) := by
    unfold L U
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.map_span]
    congr 1
    rw [← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, ← hR]
  exact LinearMap.finrank_range_of_inj hL

#print axioms top_coeff_bilinear
#print axioms coefficientMatrix_rank


/-- The ordered collisions of the `x_iG` arrays, including the diagonal. -/
noncomputable def coefficientCollisionCount (g : Coeff V F) : ℕ := by
  classical
  exact ((univ : Finset (V × V)).filter
    (fun z : V × V => mulVar g z.1 = mulVar g z.2)).card

/-- Cleared-denominator bound `D(G) ≥ |F|⁻ʳᵃⁿᵏ⁽ᴮ⁾`. -/
theorem coefficientCollision_bound [Fintype F] (g : Coeff V F)
    (hn : 2 ≤ Fintype.card V) (hg : ∀ S : Finset V, S.card ≠ Fintype.card V - 2 → g S = 0) :
    (Fintype.card V)^2 ≤ (Fintype.card F)^(coefficientMatrix g).rank * coefficientCollisionCount g := by
  classical
  let U := Submodule.span F (Set.range fun i => mulVar g i)
  let v (i : V) : U := ⟨mulVar g i, Submodule.subset_span (Set.mem_range_self i)⟩
  let : Fintype U := Fintype.ofFinite U
  have hc : Fintype.card U = (Fintype.card F)^(coefficientMatrix g).rank := by
    rw [Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, coefficientMatrix_rank g hn hg]
  have h := KiwiLean.Wave10_3Extract.multiplicity_collision_bound v univ univ (by simp)
  have heq : ((univ : Finset (V × V)).filter (fun z => v z.1 = v z.2)).card =
      coefficientCollisionCount g := by
    unfold coefficientCollisionCount
    apply congrArg Finset.card
    ext z
    simp [v, Subtype.ext_iff]
  rwa [card_univ, card_univ, hc, heq] at h

/-- Pointwise Markov input: the event of rank below `s` is bounded by the
collision fraction times `|F|^s`. This remains valid when `G=0`. -/
theorem low_rank_indicator_le [Fintype F] (g : Coeff V F)
    (hn : 2 ≤ Fintype.card V) (hg : ∀ S : Finset V, S.card ≠ Fintype.card V - 2 → g S = 0)
    (s : ℕ) :
    (if (coefficientMatrix g).rank < s then (1 : ℝ) else 0) ≤
      (Fintype.card F : ℝ)^s * ((coefficientCollisionCount g : ℝ) / (Fintype.card V : ℝ)^2) := by
  have hn' : 0 < (Fintype.card V : ℝ)^2 := by
    exact pow_pos (by exact_mod_cast (show 0 < Fintype.card V by omega)) 2
  split
  · rename_i h
    have hc := coefficientCollision_bound g hn hg
    have hp : (Fintype.card F)^(coefficientMatrix g).rank ≤ (Fintype.card F)^s :=
      Nat.pow_le_pow_right (Fintype.card_pos) h.le
    have H := hc.trans (Nat.mul_le_mul_right (coefficientCollisionCount g) hp)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn').mpr
    rw [one_mul]
    exact_mod_cast H
  · positivity

#print axioms coefficientCollision_bound
#print axioms low_rank_indicator_le

end Coefficients


section DotMixing

open KiwiLean.Wave10_3Extract KiwiLean.Wave10_3Mixing

private theorem product_push_sum {A F : Type*} [Fintype A] [DecidableEq A] [Fintype F]
    [DecidableEq F] (w : A → F → ℝ) (wp : ∀ i, ∑ x, w i x = 1) (f : (A → F) → F) :
    (∑ z, pushMass (fun x : A → F => ∏ i, w i (x i)) f z) = 1 := by
  unfold pushMass
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum]
  simp [wp]

private theorem split_push_mass {A B C F : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype F] [AddCommGroup F] [DecidableEq F]
    (e : B ⊕ C ≃ A) (w : A → F → ℝ) (f : A → F → F) (z : F) :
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

set_option maxHeartbeats 250000 in
/-- Every block of `p-1` nonzero coefficients gives one geometric contraction,
while zero coefficients and the unselected coordinates do not affect the bound. -/
theorem dot_product_mixing {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (p : ℕ) [Fact p.Prime] [NeZero p] (c : A → ZMod p) (N : ℕ)
    (hc : N*(p-1) ≤ (univ.filter (fun i => c i ≠ 0)).card)
    (w : A → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η) (z : ZMod p) :
    |(∑ y : A → ZMod p, if (∑ i, c i * y i) = z then ∏ i, w i (y i) else 0)
          - (p : ℝ)⁻¹| ≤ (1-(p:ℝ)*((1-η)/p)^(p-1))^N := by
  classical
  let F := ZMod p
  let B := Fin N × Fin (p-1)
  let S := (univ : Finset A).filter (fun i => c i ≠ 0)
  let E : B ↪ S := finProdFinEquiv.toEmbedding.trans
    ((Fin.castLEEmb hc).trans (Finset.equivFin S).symm.toEmbedding)
  let e : B ↪ A := E.trans ⟨Subtype.val, Subtype.val_injective⟩
  let C := {i : A // i ∉ Set.range e}
  let e' : B ⊕ C ≃ A := splitEmbedding e
  have he (i : B) : c (e i) ≠ 0 := (mem_filter.mp (E i).property).2
  let t (i : B) : F ≃ F := Equiv.mulLeft₀ (c (e i)) (he i)
  let a₀ : A := Classical.choice inferInstance
  let u (j : ℕ) (k : Fin (p-1)) (x : F) :=
    if h : j < N then w (e (⟨j,h⟩,k)) ((t (⟨j,h⟩,k)).symm x) else w a₀ x
  have un (j k x) : 0 ≤ u j k x := by unfold u; split <;> apply wn
  have ua (j k x) : u j k x ≤ η := by unfold u; split <;> apply wa
  have up (j k) : ∑ x, u j k x = 1 := by
    by_cases hj : j < N
    · simp only [u, dite_eq_left hj]
      exact (Equiv.sum_comp (t (⟨j,hj⟩,k)).symm (w (e (⟨j,hj⟩,k)))).trans (wp _)
    · simpa only [u, dite_eq_right hj] using wp a₀
  let U := pushMass (fun x : B → F => ∏ i, w (e i) (x i))
    (fun x => ∑ i, c (e i) * x i)
  let W := pushMass (fun x : C → F => ∏ i, w i.val (x i))
    (fun x => ∑ i, c i.val * x i)
  have hU (x : F) :
      U x = ∑ y : Fin N → Fin (p-1) → F,
        if (∑ j, ∑ k, y j k) = x then ∏ j : Fin N, ∏ k, u j k (y j k) else 0 := by
    let P : (Fin N → Fin (p-1) → F) ≃ (B → F) :=
      (Equiv.curry (Fin N) (Fin (p-1)) F).symm.trans
        (Equiv.piCongrRight (fun i : B => (t i).symm))
    unfold U pushMass
    rw [← Equiv.sum_comp P]
    apply sum_congr rfl
    intro y _
    have hP (i : B) : P y i = (t i).symm (y i.1 i.2) := rfl
    have hmul (i : B) : c (e i) * P y i = y i.1 i.2 := by
      rw [hP]
      exact (t i).apply_symm_apply _
    have hu (j : Fin N) (k : Fin (p-1)) :
        w (e (j,k)) (P y (j,k)) = u j k (y j k) := by
      rw [hP]
      simp only [u, dite_eq_left j.isLt]
    have hsum : (∑ i : B, c (e i) * P y i) = ∑ j, ∑ k, y j k := by
      calc
        _ = ∑ i : B, y i.1 i.2 := sum_congr rfl (fun i _ => hmul i)
        _ = _ := Fintype.sum_prod_type _
    have hprod : (∏ i : B, w (e i) (P y i)) = ∏ j : Fin N, ∏ k, u j k (y j k) := by
      calc
        _ = ∏ j : Fin N, ∏ k, w (e (j,k)) (P y (j,k)) := Fintype.prod_prod_type _
        _ = _ := prod_congr rfl (fun j _ => prod_congr rfl (fun k _ => hu j k))
    dsimp only
    simp only [hsum,hprod]
  have hWn (x : F) : 0 ≤ W x := by
    unfold W pushMass
    exact sum_nonneg (fun a _ => by split; exact prod_nonneg (fun _ _ => wn _ _); exact le_rfl)
  have hUs : ∑ x, U x = 1 :=
    product_push_sum (A := B) (F := F) (fun i : B => w (e i)) (fun i => wp (e i))
      (fun x : B → F => ∑ i, c (e i) * x i)
  have hWs : ∑ x, W x = 1 :=
    product_push_sum (A := C) (F := F) (fun i : C => w i.val) (fun i => wp i.val)
      (fun x : C → F => ∑ i, c i.val * x i)
  have hm (x : F) : |U x - (Fintype.card F : ℝ)⁻¹| ≤
      (1-(p:ℝ)*((1-η)/p)^(p-1))^N := by
    rw [hU,show Fintype.card F = p from ZMod.card p]
    exact finite_block_mixing p u η η1 un up ua N x
  have hx := normalized_conv_nonexpansive U W _ hUs hWs hWn hm z
  have hf : pushMass (fun y : A → F => ∏ i, w i (y i))
      (fun y => ∑ i, c i * y i) z = conv U W z := by
    have hel (i : B) : e' (Sum.inl i) = e i := rfl
    have her (i : C) : e' (Sum.inr i) = i.val := rfl
    simpa only [hel, her, U, W] using split_push_mass e' w (fun i x => c i * x) z
  rw [← hf, show Fintype.card F = p from ZMod.card p] at hx
  exact hx

#print axioms dot_product_mixing


/-- The uniform lower bound per block gives a genuine geometric contraction. -/
theorem dot_product_contraction (p : ℕ) [Fact p.Prime] {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    0 ≤ 1 - (p : ℝ) * ((1-η)/p)^(p-1) ∧
      1 - (p : ℝ) * ((1-η)/p)^(p-1) < 1 := by
  let δ : ℝ := (1-η)/p
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans_le hp
  have hd0 : 0 < δ := div_pos (sub_pos.mpr h1) hp0
  have hpδ : (p : ℝ) * δ = 1-η := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hp0.ne']
  have hd1 : δ ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have he : 1 ≤ p-1 := Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le
  have hpow : δ^(p-1) ≤ δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hd0.le hd1 he
  refine ⟨sub_nonneg.mpr ?_, sub_lt_self _ (mul_pos hp0 (pow_pos hd0 _))⟩
  have := mul_le_mul_of_nonneg_left hpow hp0.le
  change (p : ℝ) * δ^(p-1) ≤ 1
  linarith

end DotMixing

section Finish

open KiwiLean.Wave10_3Mixing KiwiLean.Wave10_3SquareZero

private theorem weighted_distance_le {I : Type*} [Fintype I] (μ q : I → ℝ)
    (hn : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (u : ℝ) :
    |(∑ i, μ i*q i)-u| ≤ ∑ i, μ i*|q i-u| := by
  have h : (∑ i, μ i*(q i-u)) = (∑ i, μ i*q i)-u := by
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [← h]
  refine (abs_sum_le_sum_abs _ univ).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hn i)]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distribution of the top coefficient after two new independent rows. -/
noncomputable def lastTwoMass (p : ℕ) [Fact p.Prime] (g : Coeff V (ZMod p))
    (a b : V → ZMod p → ℝ) (z : ZMod p) : ℝ :=
  ∑ x : V → ZMod p, (∏ i, a i (x i)) *
    (∑ y : V → ZMod p, if mulForm (mulForm g x) y univ = z then ∏ i, b i (y i) else 0)

/-- Ordered collision count normalized by the number of ordered pairs. -/
noncomputable def coefficientCollisionDensity {F : Type*} [Field F] (g : Coeff V F) : ℝ :=
  (coefficientCollisionCount g : ℝ) / (Fintype.card V : ℝ)^2

/-- The final conditional error, before averaging over the earlier rows.
Select `s` as a rank threshold and `N` as the number of scalar mixing blocks. -/
theorem last_two_rows_error (p : ℕ) [Fact p.Prime] [NeZero p] (g : Coeff V (ZMod p))
    (hn : 2 ≤ Fintype.card V) (hg : ∀ S : Finset V, S.card ≠ Fintype.card V - 2 → g S = 0)
    (s N : ℕ) (hNs : N*(p-1) ≤ s)
    (a b : V → ZMod p → ℝ)
    (an : ∀ i x, 0 ≤ a i x) (ap : ∀ i, ∑ x, a i x = 1)
    (bn : ∀ i x, 0 ≤ b i x) (bp : ∀ i, ∑ x, b i x = 1)
    (η : ℝ) (η0 : 0 ≤ η) (η1 : η < 1)
    (ac : ∀ i x, a i x ≤ η) (bc : ∀ i x, b i x ≤ η) (z : ZMod p) :
    |lastTwoMass p g a b z - (p : ℝ)⁻¹| ≤
      (p : ℝ)^s * coefficientCollisionDensity g +
      (s.choose (N*(p-1)) : ℝ) * η^(s - N*(p-1)) +
      (1-(p:ℝ)*((1-η)/p)^(p-1))^N := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let F := ZMod p
  let A := coefficientMatrix g
  let M := N*(p-1)
  let μ (x : V → F) : ℝ := ∏ i, a i (x i)
  let Q (x : V → F) := pushMass (fun y : V → F => ∏ i, b i (y i))
    (fun y => ∑ i, A.mulVec x i * y i) z
  let u := (p : ℝ)⁻¹
  let h := (1-(p:ℝ)*((1-η)/p)^(p-1))^N
  let k := (s.choose M : ℝ) * η^(s-M)
  have hh : 0 ≤ h := pow_nonneg (dot_product_contraction p η0 η1).1 _
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have μn (x : V → F) : 0 ≤ μ x := prod_nonneg (fun _ _ => an _ _)
  have μs : ∑ x, μ x = 1 := by
    unfold μ
    simpa only [ap, prod_const_one] using (Fintype.prod_sum (f := a)).symm
  have νn (y : V → F) : 0 ≤ ∏ i, b i (y i) := prod_nonneg (fun _ _ => bn _ _)
  have νs : ∑ y : V → F, ∏ i, b i (y i) = 1 := by
    simpa only [bp, prod_const_one] using (Fintype.prod_sum (f := b)).symm
  have Q1 (x : V → F) : |Q x-u| ≤ 1 := by
    have Qn : 0 ≤ Q x := by
      unfold Q pushMass
      exact sum_nonneg (fun y _ => by split; exact νn y; exact le_rfl)
    have Qs : Q x ≤ 1 := by
      unfold Q pushMass
      exact (sum_le_sum (g := fun y : V → F => ∏ i, b i (y i))
        (fun y _ => by split; exact le_rfl; exact νn y)).trans_eq νs
    rw [abs_sub_le_iff]
    exact ⟨sub_le_self _ hu0 |>.trans Qs, sub_le_self _ Qn |>.trans hu1⟩
  have he : lastTwoMass p g a b z = ∑ x, μ x*Q x := by
    unfold lastTwoMass
    apply sum_congr rfl
    intro x _
    congr 1
    unfold Q pushMass
    apply sum_congr rfl
    intro y _
    have H : (∑ j, y j * (coefficientMatrix g).mulVec x j) =
        ∑ j, A.mulVec x j * y j := sum_congr rfl (fun j _ => mul_comm _ _)
    by_cases h : (∑ j, A.mulVec x j * y j) = z
    · simp [top_coeff_bilinear,H,h]
    · simp [top_coeff_bilinear,H,h]
  change |lastTwoMass p g a b z - u| ≤ (p : ℝ)^s * coefficientCollisionDensity g + k + h
  rw [he]
  refine (weighted_distance_le μ Q μn μs u).trans ?_
  by_cases hr : s ≤ A.rank
  · have H (x : V → F) : μ x*|Q x-u| ≤
        (if (univ.filter (fun i => A.mulVec x i ≠ 0)).card ≤ M then μ x else 0) + μ x*h := by
      split
      · exact le_add_of_nonneg_right (mul_nonneg (μn x) hh) |>.trans' (mul_le_of_le_one_right (μn x) (Q1 x))
      · rename_i hnz
        rw [zero_add]
        have HC : N*(p-1) ≤ (univ.filter (fun i => A.mulVec x i ≠ 0)).card :=
          le_of_lt (lt_of_not_ge hnz)
        exact mul_le_mul_of_nonneg_left (dot_product_mixing p (A.mulVec x) N HC b bn bp η η1 bc z) (μn x)
    refine (sum_le_sum (fun x _ => H x)).trans ?_
    rw [sum_add_distrib, ← Finset.sum_mul, μs, one_mul]
    have HB := rank_spread_mass A s M hNs hr a an ap η η0 ac
    have HD : 0 ≤ (p:ℝ)^s * coefficientCollisionDensity g := by
      unfold coefficientCollisionDensity
      positivity
    linarith
  · have H := low_rank_indicator_le g hn hg s
    rw [ZMod.card, ite_eq_left (lt_of_not_ge hr)] at H
    change 1 ≤ (p:ℝ)^s * coefficientCollisionDensity g at H
    refine (sum_le_sum (g := μ) (fun x _ => mul_le_of_le_one_right (μn x) (Q1 x))).trans ?_
    rw [μs]
    linarith

#print axioms dot_product_contraction
#print axioms last_two_rows_error

end Finish

end KiwiLean.Wave10_3Spread
