import KiwiLean.R193ProductEndpoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Product-test and moderate-volume capstone for discrete slicing

The product test (3) in R193 uses only the first `j` polar minima and the
parity quotient of the true lattice in the common kernel. Although the minima
here are defined by infima, the exact integer label count does not require
attainment: choose each normal at a witnessed radius strictly smaller than
the successor of the corresponding integer floor.
-/

open scoped BigOperators Classical Pointwise

namespace KiwiLean.R193EasyProduct

open R193UpperCollision (Grid Space realGrid intDot evaluation evaluation_realGrid ShortNormal
  closedPolar shortNormal_iff_mem_scaled_polar LatticeSpanned centralSection
  mem_centralSection_iff finrank_centralSection sectionPoints card_sectionPoints_eq_ncard)
open R193Dyadic (realify residue shortSpan normalizedDifference realify_normalizedDifference
  normalizedDifference_spec card_residues_two_le)
open R193Minima (successiveMinimum rankRadii rankRadii_polar_nonempty
  successiveMinimum_le_successiveMinimum polar_successiveMinimum_one_le initialMinimaProduct
  SpansWithLatticePoints exists_outer_coordinate_bound bodyLatticePoints mem_bodyLatticePoints_iff)
open R193SectionLattice (centralSection_latticeSpanned)
open R193ProductEndpoint (ReverseVolumeProductBound standardVolumeScale standardVolumeScale_pos
  polar_estimates_of_reverse_volume_product)

variable {n : ℕ}

/-- A short initial product of a positive nondecreasing sequence is at
most the corresponding power of a scale bounding the full product. -/
theorem initial_product_le_scale_pow (a : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n)
    {T : ℝ} (hT : 0 < T) (ha : ∀ i < n, 0 < a i)
    (hmono : ∀ i k, i ≤ k → k < n → a i ≤ a k)
    (hTotal : (∏ i ∈ Finset.range n, a i) ≤ T^n) :
    (∏ i ∈ Finset.range j, a i) ≤ T^j := by
  by_cases h : ∀ i < j, a i ≤ T
  · simpa only [Finset.prod_const, Finset.card_range] using
      (Finset.prod_le_prod₀ (fun i hi => (ha i ((Finset.mem_range.mp hi).trans_le hj)).le)
        (fun i hi => h i (Finset.mem_range.mp hi)) :
        (∏ i ∈ Finset.range j, a i) ≤ ∏ _i ∈ Finset.range j, T)
  · push Not at h
    obtain ⟨i, hi, hTi⟩ := h
    have hTail : T^(n-j) ≤ ∏ k ∈ Finset.Ico j n, a k := by
      simpa only [Finset.prod_const, Nat.card_Ico] using
        (Finset.prod_le_prod₀ (fun _ _ => hT.le) (fun k hk =>
          hTi.le.trans (hmono i k (hi.le.trans (Finset.mem_Ico.mp hk).1)
            (Finset.mem_Ico.mp hk).2)) :
          (∏ _k ∈ Finset.Ico j n, T) ≤ ∏ k ∈ Finset.Ico j n, a k)
    have hNonneg : 0 ≤ ∏ k ∈ Finset.range j, a k :=
      Finset.prod_nonneg (fun k hk => (ha k ((Finset.mem_range.mp hk).trans_le hj)).le)
    apply le_of_mul_le_mul_right ?_ (pow_pos hT (n-j))
    calc
      _ ≤ (∏ k ∈ Finset.range j, a k) * ∏ k ∈ Finset.Ico j n, a k :=
        mul_le_mul_of_nonneg_left hTail hNonneg
      _ = ∏ k ∈ Finset.range n, a k := Finset.prod_range_mul_prod_Ico a hj
      _ ≤ T^n := hTotal
      _ = T^j * T^(n-j) := by rw [← pow_add, Nat.add_sub_of_le hj]

private noncomputable def polarFloor (K : Set (Space n)) (i : ℕ) : ℤ :=
  ⌊successiveMinimum (closedPolar K) i⌋

private theorem exists_short_normal_outside (K : Set (Space n))
    (hK : IsCompact K) (hSym : ∀ x ∈ K, -x ∈ K) {i : ℕ} (hi : i < n)
    (W : Submodule ℝ (Space n)) (hW : Module.finrank ℝ W = i) :
    ∃ u : Grid n, realGrid u ∉ W ∧ ∀ x : Grid n, realGrid x ∈ K →
      |intDot u x| ≤ polarFloor K i := by
  have hfloor : successiveMinimum (closedPolar K) i < (polarFloor K i : ℝ) + 1 :=
    Int.lt_floor_add_one _
  obtain ⟨r, hr, hrfloor⟩ := exists_lt_of_csInf_lt (rankRadii_polar_nonempty hSym hK hi) hfloor
  have hnot : ¬ shortSpan (closedPolar K) ⊤ r ≤ W := by
    intro h
    have hrank : i + 1 ≤ Module.finrank ℝ (shortSpan (closedPolar K) ⊤ r) := hr.2
    have hdim : Module.finrank ℝ (shortSpan (closedPolar K) ⊤ r) ≤ Module.finrank ℝ W :=
      Submodule.finrank_mono h
    rw [hW] at hdim
    exact Nat.not_succ_le_self i (hrank.trans hdim)
  have hex : ∃ u : Grid n, realGrid u ∈ r • closedPolar K ∧ realGrid u ∉ W := by
    by_contra! h
    apply hnot
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu.2
  obtain ⟨u, hu, huW⟩ := hex
  have huShort : ShortNormal K r u := (shortNormal_iff_mem_scaled_polar hSym hr.1 u).mpr hu
  refine ⟨u, huW, fun x hx => ?_⟩
  have hux : |(intDot u x : ℝ)| ≤ r := by simpa only [evaluation_realGrid] using huShort _ hx
  have huxInt : |intDot u x| < polarFloor K i + 1 := by exact_mod_cast hux.trans_lt hrfloor
  omega

private theorem exists_floor_normals (K : Set (Space n)) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K) {j : ℕ} (hj : j ≤ n) :
    ∃ u : Fin j → Grid n, LinearIndependent ℝ (fun i => realGrid (u i)) ∧
      ∀ (i : Fin j) (x : Grid n), realGrid x ∈ K → |intDot (u i) x| ≤ polarFloor K i := by
  induction j with
  | zero =>
      let u : Fin 0 → Grid n := Fin.elim0
      exact ⟨u, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ j ih =>
      obtain ⟨u, huInd, huBound⟩ := ih (by omega)
      let W := Submodule.span ℝ (Set.range (fun i => realGrid (u i)))
      have hW : Module.finrank ℝ W = j := by
        simpa only [W, Fintype.card_fin] using finrank_span_eq_card huInd
      obtain ⟨z, hz, hzBound⟩ := exists_short_normal_outside K hK hSym (by omega : j < n) W hW
      refine ⟨Fin.snoc u z, ?_, ?_⟩
      · convert huInd.finSnoc (x := realGrid z) hz using 1
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      · intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa only [Fin.snoc_last, Fin.val_last] using hzBound
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using huBound k

private theorem card_le_labelCount_mul {A B : Type*} [DecidableEq B]
    (P : Finset A) (label : A → B) (m : ℕ)
    (h : ∀ b ∈ P.image label, (P.filter fun x => label x = b).card ≤ m) :
    P.card ≤ (P.image label).card * m := calc
  P.card = ∑ b ∈ P.image label, (P.filter fun x => label x = b).card :=
    Finset.card_eq_sum_card_image label P
  _ ≤ ∑ _b ∈ P.image label, m := Finset.sum_le_sum h
  _ = _ := by simp

private def normalLabel {j : ℕ} (u : Fin j → Grid n) (x : Grid n) : Fin j → ℤ :=
  fun i => intDot (u i) x

private theorem difference_mem_kernel_of_label_eq {j : ℕ} (u : Fin j → Grid n)
    {x y : Grid n} (h : normalLabel u x = normalLabel u y) :
    realGrid (x - y) ∈ centralSection (Submodule.span ℝ (Set.range (fun i => realGrid (u i)))) := by
  apply (mem_centralSection_iff _ _).mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hInt : intDot (u i) x = intDot (u i) y := congrFun h i
  change evaluation (realGrid (x-y)) (realGrid (u i)) = 0
  rw [R193UpperCollision.realGrid_sub]
  change R193UpperCollision.dotBilin (realGrid x - realGrid y) (realGrid (u i)) = 0
  rw [map_sub, LinearMap.sub_apply]
  change evaluation (realGrid x) (realGrid (u i)) - evaluation (realGrid y) (realGrid (u i)) = 0
  rw [evaluation_realGrid, evaluation_realGrid, hInt, sub_self]

/-- A fiber lies in a coset of the actual lattice in `H`. Translation into
`H` changes its residue image only by a translation modulo two. -/
private theorem card_residueImage_le_of_differences (F : Finset (Grid n))
    (H : Submodule ℝ (Space n)) (hDiff : ∀ x ∈ F, ∀ y ∈ F, realGrid (x-y) ∈ H) :
    (F.image (residue 2)).card ≤ 2^Module.finrank ℝ H := by
  by_cases h : F.Nonempty
  · obtain ⟨y, hy⟩ := h
    let D := F.image (fun x => x - y)
    have hD : ∀ z ∈ D, realify z ∈ H := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hDiff x hx y hy
    let translate := fun z : Fin n → ZMod 2 => z + residue 2 y
    have hImage : F.image (residue 2) ⊆ (D.image (residue 2)).image translate := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨residue 2 (x-y), Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ hx), ?_⟩
      funext i
      change (((x i - y i : ℤ) : ZMod 2) + (y i : ZMod 2)) = (x i : ZMod 2)
      rw [Int.cast_sub, sub_add_cancel]
    exact (Finset.card_le_card hImage).trans
      (Finset.card_image_le.trans (card_residues_two_le D H hD))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- In one parity class, subtract its anchor and halve. This preserves
integrality and lands in `K ∩ H`; equality of halves implies equality
of the original integer points. -/
private theorem card_one_parity_class_le (K : Set (Space n)) (hConv : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (F Q : Finset (Grid n)) (H : Submodule ℝ (Space n))
    (hF : ∀ x ∈ F, realGrid x ∈ K)
    (hDiff : ∀ x ∈ F, ∀ y ∈ F, realGrid (x-y) ∈ H)
    (hQ : ∀ z : Grid n, realGrid z ∈ K → realGrid z ∈ H → z ∈ Q)
    (b : Fin n → ZMod 2) :
    (F.filter fun x => residue 2 x = b).card ≤ Q.card := by
  let C := F.filter fun x => residue 2 x = b
  by_cases h : C.Nonempty
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hyF, hyb⟩ := Finset.mem_filter.mp hy
    let f := normalizedDifference 2 y
    have hmem (x : Grid n) (hx : x ∈ C) := Finset.mem_filter.mp hx
    have hResid (x : Grid n) (hx : x ∈ C) : residue 2 x = residue 2 y :=
      (hmem x hx).2.trans hyb.symm
    have hMaps : Set.MapsTo f (C : Set (Grid n)) Q := by
      intro x hx
      have hxC : x ∈ C := hx
      have hxF : x ∈ F := (hmem x hxC).1
      have hEq : realGrid (f x) = (1 / 2 : ℝ) • (realGrid x - realGrid y) := by
        rw [one_div]
        change realify (f x) = (2 : ℝ)⁻¹ • (realify x - realify y)
        exact realify_normalizedDifference (by decide : 0 < (2 : ℕ)) (hResid x hxC)
      apply hQ
      · rw [hEq, smul_sub, sub_eq_add_neg, ← smul_neg]
        exact hConv (hF x hxF) (hSym _ (hF y hyF)) (by norm_num) (by norm_num)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      · rw [hEq, ← R193UpperCollision.realGrid_sub]
        exact H.smul_mem _ (hDiff x hxF y hyF)
    have hInj : Set.InjOn f (C : Set (Grid n)) := by
      intro x hx z hz hxz
      funext i
      have hxi := normalizedDifference_spec (hResid x hx) i
      have hzi := normalizedDifference_spec (hResid z hz) i
      have heq := congrFun hxz i
      change normalizedDifference 2 y x i = normalizedDifference 2 y z i at heq
      omega
    exact Finset.card_le_card_of_injOn f hMaps hInj
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    change C.card ≤ Q.card
    simp [h0]

private theorem card_label_fiber_le (K : Set (Space n)) (hConv : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (P : Finset (Grid n)) (hP : ∀ x ∈ P, realGrid x ∈ K)
    (hFull : ∀ x : Grid n, realGrid x ∈ K → x ∈ P)
    {j : ℕ} (u : Fin j → Grid n) (b : Fin j → ℤ) :
    let W := Submodule.span ℝ (Set.range (fun i => realGrid (u i)))
    (P.filter fun x => normalLabel u x = b).card ≤
      2^Module.finrank ℝ (centralSection W) * (sectionPoints P W).card := by
  intro W
  let F := P.filter fun x => normalLabel u x = b
  let H := centralSection W
  have hFK : ∀ x ∈ F, realGrid x ∈ K := fun x hx => hP x (Finset.mem_filter.mp hx).1
  have hDiff : ∀ x ∈ F, ∀ y ∈ F, realGrid (x-y) ∈ H := by
    intro x hx y hy
    exact difference_mem_kernel_of_label_eq u
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hQ : ∀ z : Grid n, realGrid z ∈ K → realGrid z ∈ H → z ∈ sectionPoints P W := by
    intro z hzK hzH
    rw [R193UpperCollision.sectionPoints_eq_filter_centralSection]
    exact Finset.mem_filter.mpr ⟨hFull z hzK, hzH⟩
  calc
    F.card ≤ (F.image (residue 2)).card * (sectionPoints P W).card :=
      card_le_labelCount_mul F (residue 2) _ (fun b _ =>
        card_one_parity_class_le K hConv hSym F (sectionPoints P W) H hFK hDiff hQ b)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_residueImage_le_of_differences F H hDiff)

private theorem card_joint_labels_le (K : Set (Space n)) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (P : Finset (Grid n)) (hP : ∀ x ∈ P, realGrid x ∈ K)
    {j : ℕ} (hj : j ≤ n) (u : Fin j → Grid n)
    (hu : ∀ (i : Fin j) (x : Grid n), realGrid x ∈ K → |intDot (u i) x| ≤ polarFloor K i) :
    ((P.image (normalLabel u)).card : ℝ) ≤ (3 : ℝ)^j * initialMinimaProduct (closedPolar K) j := by
  let B := Fintype.piFinset (fun i : Fin j => Finset.Icc (-polarFloor K i) (polarFloor K i))
  have hB : P.image (normalLabel u) ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr (abs_le.mp (hu i x (hP x hx)))
  have hIcc (i : Fin j) :
      ((Finset.Icc (-polarFloor K i) (polarFloor K i)).card : ℝ) ≤
        3 * successiveMinimum (closedPolar K) i := by
    have hmin := polar_successiveMinimum_one_le hSym hK hSpan (i.isLt.trans_le hj)
    have hb : 0 ≤ polarFloor K i := Int.le_floor.mpr (by simpa only [Int.cast_zero] using
      (zero_le_one.trans hmin))
    have hcard := Int.card_Icc_of_le (a := -polarFloor K i) (b := polarFloor K i) (by omega)
    have hcardReal :
        ((Finset.Icc (-polarFloor K i) (polarFloor K i)).card : ℝ) =
          (polarFloor K i : ℝ) + 1 - (-(polarFloor K i : ℝ)) := by
      exact_mod_cast hcard
    have hfloor : (polarFloor K i : ℝ) ≤ successiveMinimum (closedPolar K) i := Int.floor_le _
    rw [hcardReal]
    linarith
  calc
    _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hB
    _ = ∏ i : Fin j, ((Finset.Icc (-polarFloor K i) (polarFloor K i)).card : ℝ) := by
      simp only [B, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i : Fin j, 3 * successiveMinimum (closedPolar K) i :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hIcc i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        initialMinimaProduct, Fin.prod_univ_eq_prod_range]

/-- Exact product test (3) for the entire standard-lattice count. The
common kernel is lattice-spanned and has codimension `j`. No volume
hypothesis, sample-size claim, or Minkowski estimate is needed here. -/
theorem product_test_lattice_slice (K : Set (Space n)) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (j : ℕ) (hj : j ≤ n) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n - j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤
        (2 : ℝ)^(n-j) * 3^j * initialMinimaProduct (closedPolar K) j *
          ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨u, huInd, huBound⟩ := exists_floor_normals K hK hSym hj
  obtain ⟨M, _, hOuter⟩ := exists_outer_coordinate_bound hK
  let P := bodyLatticePoints K M
  have hP : ∀ x : Grid n, x ∈ P ↔ realGrid x ∈ K := mem_bodyLatticePoints_iff hOuter
  let W := Submodule.span ℝ (Set.range (fun i => realGrid (u i)))
  have hW : LatticeSpanned W := by
    refine ⟨Finset.univ.image u, ?_⟩
    simp only [W, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp']
  have hWdim : Module.finrank ℝ W = j := by
    simpa only [W, Fintype.card_fin] using finrank_span_eq_card huInd
  have hHdim : Module.finrank ℝ (centralSection W) = n-j := by
    rw [finrank_centralSection, hWdim]
  have hLabels := card_joint_labels_le K hK hSym hSpan P (fun x hx => (hP x).mp hx) hj u huBound
  have hFiber (b : Fin j → ℤ) : (P.filter fun x => normalLabel u x = b).card ≤
      2^(n-j) * (sectionPoints P W).card := by
    have h := card_label_fiber_le K hConv hSym P
      (fun x hx => (hP x).mp hx) (fun x hx => (hP x).mpr hx) u b
    change (P.filter fun x => normalLabel u x = b).card ≤
      2^Module.finrank ℝ (centralSection W) * (sectionPoints P W).card at h
    rw [hHdim] at h
    exact h
  have hCount : P.card ≤ (P.image (normalLabel u)).card * (2^(n-j) * (sectionPoints P W).card) :=
    card_le_labelCount_mul _ _ _ (fun b _ => hFiber b)
  have hPCard : P.card = (K ∩ Set.range (@realGrid n)).ncard := by
    simpa [centralSection] using
      card_sectionPoints_eq_ncard K P hP (⊥ : Submodule ℝ (Space n))
  refine ⟨centralSection W, centralSection_latticeSpanned hW, hHdim, ?_⟩
  rw [← hPCard, ← card_sectionPoints_eq_ncard K P hP W]
  calc
    (P.card : ℝ) ≤ ((P.image (normalLabel u)).card : ℝ) *
        (2^(n-j) * ((sectionPoints P W).card : ℝ)) := by exact_mod_cast hCount
    _ ≤ ((3 : ℝ)^j * initialMinimaProduct (closedPolar K) j) *
        (2^(n-j) * ((sectionPoints P W).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hLabels (by positivity)
    _ = _ := by ring

private theorem easy_product_factor_le {n j : ℕ} {T P : ℝ} (hT : 0 < T)
    (hP : 0 ≤ P) (hPUpper : P ≤ T^j)
    (hEasy : n ≤ 2*j ∨ P ≤ (1/2 : ℝ)^n * T^j) :
    (2 : ℝ)^(n-j) * 3^j * P ≤ (6*T)^j := by
  rcases hEasy with hLarge | hSmall
  · have hpow : (2 : ℝ)^(n-j) ≤ 2^j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (2 : ℝ)^j * 3^j * T^j :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity)) hPUpper hP (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  · have hpow : (2 : ℝ)^(n-j) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc
      _ ≤ (2 : ℝ)^n * 3^j * ((1/2 : ℝ)^n * T^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity)) hSmall hP (by positivity)
      _ = ((2 : ℝ)^n * (1/2 : ℝ)^n) * (3^j * T^j) := by ring
      _ = (3*T)^j := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

/-- Both easy branches of the source, with the sharper factor `(6T)^j`. -/
theorem easy_product_lattice_slice (K : Set (Space n)) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (j : ℕ) (hj : j ≤ n) {T : ℝ} (hT : 0 < T)
    (hTotal : initialMinimaProduct (closedPolar K) n ≤ T^n)
    (hEasy : n ≤ 2*j ∨ initialMinimaProduct (closedPolar K) j ≤ (1/2 : ℝ)^n * T^j) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6*T)^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  let a := successiveMinimum (closedPolar K)
  have hPos : ∀ i < n, 0 < a i := fun i hi =>
    zero_lt_one.trans_le (polar_successiveMinimum_one_le hSym hK hSpan hi)
  have hMono : ∀ i k, i ≤ k → k < n → a i ≤ a k := fun _ _ hle hk =>
    successiveMinimum_le_successiveMinimum _ hle (rankRadii_polar_nonempty hSym hK hk)
  have hPrefix : initialMinimaProduct (closedPolar K) j ≤ T^j :=
    initial_product_le_scale_pow a hj hT hPos hMono hTotal
  have hNonneg : 0 ≤ initialMinimaProduct (closedPolar K) j :=
    Finset.prod_nonneg (fun i hi => (hPos i ((Finset.mem_range.mp hi).trans_le hj)).le)
  obtain ⟨H, hH, hDim, hCard⟩ := product_test_lattice_slice K hK hConv hSym hSpan j hj
  exact ⟨H, hH, hDim, hCard.trans (mul_le_mul_of_nonneg_right
    (easy_product_factor_le hT hNonneg hPrefix hEasy) (by positivity))⟩

/-- The whole moderate-volume case in the standard lattice, without a
product-case restriction. The only external quantitative premise is
the reverse volume-product bound for the actual body and its polar.
Neither the large-volume case nor arbitrary-lattice normalization is
part of this theorem. -/
theorem moderate_volume_standard_lattice_slice (K : Set (Space n)) (hn : 2 ≤ n)
    (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K) (hConv : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (hvol : standardVolumeScale K ≤ (16 : ℝ)^n)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hReverse : ReverseVolumeProductBound K) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤
        (6 * ((2 : ℝ)^16 * standardVolumeScale K))^j *
          ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  let T := standardVolumeScale K
  have hT : 0 < T := standardVolumeScale_pos K
    (lt_trans Nat.zero_lt_one (hj.trans_lt hjn)) hK hOrigin
  obtain ⟨hAll, hPolar⟩ := polar_estimates_of_reverse_volume_product K hn hK hOrigin hSym hSpan hReverse
  by_cases hEasy : n ≤ 2*j ∨ initialMinimaProduct (closedPolar K) j ≤ (1/2 : ℝ)^n * T^j
  · obtain ⟨H, hH, hDim, hCard⟩ := easy_product_lattice_slice K hK hConv hSym hSpan
      j hjn.le hT hAll hEasy
    have hFac : (6*T)^j ≤ (6 * ((2 : ℝ)^16 * T))^j := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ)^16 by norm_num]
    exact ⟨H, hH, hDim, hCard.trans (mul_le_mul_of_nonneg_right hFac (by positivity))⟩
  · have hSmall : 2*j < n := lt_of_not_ge (fun h => hEasy (Or.inl h))
    have hHard : (1/2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j :=
      lt_of_not_ge (fun h => hEasy (Or.inr h))
    exact R193ModerateLattice.moderate_volume_lattice_slice_of_total_product_and_polar_volume
      K hK hOrigin hSym hSpan hT hvol j hSmall hAll hHard hPolar

end KiwiLean.R193EasyProduct
