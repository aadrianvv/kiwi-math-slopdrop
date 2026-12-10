import KiwiLean.Wave51_2ForestSupport.LeafConcentration

namespace KiwiLean.Wave51_2

open Filter Topology

theorem weightedPr_mono (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (n m : ℕ)
    (p q : SizeClass n m → Prop) (h : ∀ w, p w → q w) :
    weightedPr φ n m p ≤ weightedPr φ n m q := by
  classical
  unfold weightedPr
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => wordWeight_nonneg φ hnn _))
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : p w
  · simp [hp,h w hp]
  · by_cases hq : q w
    · simp [hp,hq,wordWeight_nonneg φ hnn w.val]
    · simp [hp,hq]

noncomputable def wordLaw (φ : ℤ → ℝ) {n m : ℕ} (w : SizeClass n m) : ℝ :=
  wordWeight φ w.val / partitionZ φ n m

/-- Zero-radius concentration and the exact law give the limit after averaging over
the actual size-conditioned word weights. -/
theorem zeroRadius_normalized_histogram_mixture (φ : ℤ → ℝ)
    (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1) (hz : ZeroRadius φ)
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < partitionZ φ (N t) m) :
    Tendsto (fun t => ∑ w : SizeClass (N t) m,
      wordLaw φ w * (forestPmf w.val m (m-1) : ℝ)) atTop (𝓝 1) := by
  classical
  let h (t : ℕ) (w : SizeClass (N t) m) := w.val
  let W (t : ℕ) (w : SizeClass (N t) m) := wordLaw φ w
  change Tendsto (stateAverage W (fun t w => (forestPmf (h t w) m (m-1) : ℝ))) atTop (𝓝 1)
  apply weighted_forest_transfer_in_probability h m hm W
  · intro t w
    exact div_nonneg (wordWeight_nonneg φ hnn w.val) (hZ t).le
  · intro t
    simp only [W,wordLaw,← Finset.sum_div]
    exact div_self (hZ t).ne'
  · filter_upwards [hN.eventually_ge_atTop (m+1)] with t ht w
    refine ⟨?_,w.property.2.2.1,w.property.2.1⟩
    change m < w.val.length
    rw [w.property.1]
    omega
  · intro ε hε
    let x (t : ℕ) (w : SizeClass (N t) m) := ((w.val.count (-1) : ℝ) / (((w.val.length-1 : ℕ) : ℝ)))
    change Tendsto (lowerTail W x ε) atTop (𝓝 0)
    have hlim := (leaf_deficit_concentration φ hnn h0 hz m hm ε hε).comp hN
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall (fun t => Finset.sum_nonneg (fun w _ => by
        unfold W wordLaw
        split_ifs
        · exact div_nonneg (wordWeight_nonneg φ hnn w.val) (hZ t).le
        · exact le_rfl))
    · filter_upwards [hN.eventually_ge_atTop (m+1)] with t ht
      have hh : lowerTail W x ε t =
          weightedPr φ (N t) m (fun w => x t w ≤ 1-ε) := by
        unfold lowerTail weightedPr W wordLaw
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro w _
        split_ifs <;> simp
      rw [hh]
      apply weightedPr_mono φ hnn
      intro w hw
      change ((w.val.count (-1) : ℝ) / (((w.val.length-1 : ℕ) : ℝ))) ≤ 1-ε at hw
      rw [w.property.1] at hw
      have hN0 : (0 : ℝ) < (((N t-1 : ℕ) : ℝ)) := by
        exact_mod_cast (show 0 < N t-1 by omega)
      have hepsilon : 0 ≤ 1-ε := (div_nonneg (by positivity) hN0.le).trans hw
      have hy := (div_le_iff₀ hN0).mp hw
      have hcast : (((N t-1 : ℕ) : ℝ)) ≤ N t := by exact_mod_cast Nat.sub_le (N t) 1
      have hh := hy.trans (mul_le_mul_of_nonneg_left hcast hepsilon)
      linarith

noncomputable def averageFiber {α : Type} [Fintype α]
    (R : α → α → Prop) (P : α → Prop) (x : α) : ℝ := by
  classical
  exact (∑ y : α, if R x y ∧ P y then (1 : ℝ) else 0) /
    (Nat.card {y // R x y} : ℝ)

theorem weighted_average_fibres {α : Type} [Fintype α]
    (R : α → α → Prop) (hR : Equivalence R)
    (P : α → Prop) [DecidablePred P] (μ : α → ℝ) (hw : ∀ x y, R x y → μ x = μ y) :
    (∑ x : α, μ x * averageFiber R P x) = ∑ x : α, if P x then μ x else 0 := by
  classical
  let C (x : α) : ℝ := Nat.card {y // R x y}
  have Hcount (x : α) : C x = ∑ y : α, if R x y then (1 : ℝ) else 0 := by
    dsimp [C]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  have he (x y : α) (h : R x y) : C x = C y := by
    let e : {a // R x a} ≃ {a // R y a} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun a =>
        ⟨fun h' => hR.trans (hR.symm h) h',fun h' => hR.trans h h'⟩)
    dsimp [C]
    congr 1
    exact Nat.card_congr e
  have hc (x : α) : C x ≠ 0 := by
    have _ : Nonempty {y // R x y} := ⟨⟨x,hR.refl x⟩⟩
    have hp : 0 < Nat.card {y // R x y} := Nat.card_pos
    dsimp [C]
    exact_mod_cast Nat.ne_of_gt hp

  have Hterm (x : α) : μ x * averageFiber R P x =
      ∑ y : α, if R x y ∧ P y then μ x / C x else 0 := by
    unfold averageFiber
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs
    · rw [mul_one]
    · rw [mul_zero,zero_div]
  simp_rw [Hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hp : P y
  · have H : (∑ x : α, if R x y ∧ P y then μ x / C x else 0) =
        ∑ x : α, (if R y x then (1 : ℝ) else 0) * (μ y / C y) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hr : R x y
      · simp [hr,hR.symm hr,hp,hw x y hr,he x y hr]
      · have nh : ¬R y x := fun HH => hr (hR.symm HH)
        simp [hr,nh]
    rw [H,← Finset.sum_mul,← Hcount]
    rw [ite_eq_left hp]
    field_simp [hc y]
  · simp [hp]

noncomputable def sizeBlocks {n m : ℕ} (w : SizeClass n m) : BlockClass m w.val :=
    (blocksWordsEquiv w.val m).symm ⟨⟨w.val,List.Perm.refl _⟩,w.property.2⟩

theorem blockWords_val (h : List ℤ) (m : ℕ) (b : BlockClass m h) :
    (blocksWordsEquiv h m b).val.val = b.val.flatten := rfl

theorem sizeBlocks_flatten {n m : ℕ} (w : SizeClass n m) :
    (sizeBlocks w).val.flatten = w.val := by
  rw [← blockWords_val]
  unfold sizeBlocks
  rw [Equiv.apply_symm_apply]

noncomputable def singletonCount {n m : ℕ} (w : SizeClass n m) : ℕ :=
  (leafTrees (sizeBlocks w)).card

noncomputable def fibreEquiv {n m : ℕ} (x : SizeClass n m) :
    {w : SizeClass n m // x.val.Perm w.val} ≃ BlockClass m x.val := by
  let e : {w : SizeClass n m // x.val.Perm w.val} ≃
      {w : PermWords x.val // ForestWord m w.val} := by
    refine
      { toFun := fun w => ⟨⟨w.val.val,w.property.symm⟩,w.val.property.2⟩
        invFun := fun w => ⟨⟨w.val.val,w.val.property.length_eq.trans x.property.1,w.property⟩,w.val.property.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact e.trans (blocksWordsEquiv x.val m).symm

theorem fibreEquiv_blocks_val {n m : ℕ} (x : SizeClass n m)
    (w : {w : SizeClass n m // x.val.Perm w.val}) :
    (fibreEquiv x w).val = (sizeBlocks w.val).val := by
  apply flatten_inj (fibreEquiv x w).property.2.1 (sizeBlocks w.val).property.2.1
  rw [sizeBlocks_flatten, ← blockWords_val x.val m]
  unfold fibreEquiv
  simp
  rfl

theorem leafTrees_eq_of_blocks_val {m : ℕ} {h h' : List ℤ} {b : BlockClass m h} {c : BlockClass m h'}
    (hval : b.val = c.val) : leafTrees b = leafTrees c := by
  obtain ⟨l,hb⟩ := b
  obtain ⟨l',hc⟩ := c
  simp only at hval
  subst l'
  rfl

theorem fibreEquiv_singleton_count {n m : ℕ} (x : SizeClass n m)
    (w : {w : SizeClass n m // x.val.Perm w.val}) :
    (leafTrees (fibreEquiv x w)).card = singletonCount w.val := by
  rw [leafTrees_eq_of_blocks_val (fibreEquiv_blocks_val x w),singletonCount]

open Filter Topology

theorem averageFiber_eq_forestPmf {n m : ℕ} (x : SizeClass n m) (j : ℕ) :
    averageFiber (fun w z : SizeClass n m => w.val.Perm z.val)
      (fun z => singletonCount z = j) x = (forestPmf x.val m j : ℝ) := by
  classical
  let R (w : SizeClass n m) := x.val.Perm w.val
  let P (w : SizeClass n m) := singletonCount w = j
  have HC := Nat.card_congr (fibreEquiv x)
  let e1 : {w : SizeClass n m // R w ∧ P w} ≃ {w : {z // R z} // P w.val} :=
    { toFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
      invFun := fun w => ⟨w.val.val, w.val.property, w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : {w : {z // R z} // P w.val} ≃ {b : BlockClass m x.val // (leafTrees b).card = j} :=
    Equiv.subtypeEquiv (fibreEquiv x) (fun w => by rw [fibreEquiv_singleton_count])
  have HP := Nat.card_congr (e1.trans e2)
  have HI : (Nat.card {z // R z ∧ P z} : ℝ) = ∑ z : SizeClass n m, if R z ∧ P z then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  unfold forestPmf qcard averageFiber
  push_cast
  rw [← HC, ← HP]
  congr 1
  rw [HI]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hh : R z ∧ P z
  · rw [ite_eq_left (show x.val.Perm z.val ∧ singletonCount z = j from hh),ite_eq_left hh]
  · rw [ite_eq_right (show ¬(x.val.Perm z.val ∧ singletonCount z = j) from hh),ite_eq_right hh]

theorem weightedPr_eq_mixture (φ : ℤ → ℝ) (n m j : ℕ) :
    weightedPr φ n m (fun w => singletonCount w = j) =
      ∑ w : SizeClass n m, wordLaw φ w * (forestPmf w.val m j : ℝ) := by
  classical
  let R (w z : SizeClass n m) := w.val.Perm z.val
  let P (w : SizeClass n m) := singletonCount w = j
  have hr : Equivalence R := ⟨fun _ => List.Perm.refl _,fun h => h.symm,fun h h' => h.trans h'⟩
  have hw (x y : SizeClass n m) (h : R x y) : wordLaw φ x = wordLaw φ y := by
    unfold wordLaw
    rw [wordWeight_perm φ h]
  have H := weighted_average_fibres R hr P (wordLaw φ) hw
  change weightedPr φ n m P = _
  unfold weightedPr
  rw [Finset.sum_div]
  calc
    _ = ∑ x : SizeClass n m, if P x then wordLaw φ x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : P x
      · rw [ite_eq_left hh,ite_eq_left hh]
        rfl
      · rw [ite_eq_right hh, ite_eq_right hh,zero_div]
    _ = ∑ x : SizeClass n m, wordLaw φ x * averageFiber R P x := H.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show averageFiber R P x = (forestPmf x.val m j : ℝ) from averageFiber_eq_forestPmf x j]

/-- At admissible sizes, one nonsingleton component occurs with probability tending to one. -/
theorem zeroRadius_one_nonsingleton_normalized (φ : ℤ → ℝ)
    (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1) (hz : ZeroRadius φ)
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < partitionZ φ (N t) m) :
    Tendsto (fun t => weightedPr φ (N t) m (fun w => singletonCount w = m-1)) atTop (𝓝 1) := by
  simp_rw [weightedPr_eq_mixture]
  exact zeroRadius_normalized_histogram_mixture φ hnn h0 hz m hm N hN hZ

open Filter Topology

theorem wordWeight_scale (φ : ℤ → ℝ) (c : ℝ) (w : List ℤ) :
    wordWeight (fun a => c*φ a) w = c^w.length * wordWeight φ w := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih =>
    change (c*φ a) * wordWeight (fun a => c*φ a) w = c^(w.length+1) * (φ a * wordWeight φ w)
    rw [ih,pow_succ]
    ring

theorem partitionZ_scale (φ : ℤ → ℝ) (c : ℝ) (n m : ℕ) :
    partitionZ (fun a => c*φ a) n m = c^n * partitionZ φ n m := by
  unfold partitionZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [wordWeight_scale,w.property.1]

theorem weightedPr_scale (φ : ℤ → ℝ) (c : ℝ) (hc : c ≠ 0) (n m : ℕ) (p : SizeClass n m → Prop) :
    weightedPr (fun a => c*φ a) n m p = weightedPr φ n m p := by
  classical
  unfold weightedPr
  rw [partitionZ_scale]
  have H :
      (∑ w : SizeClass n m, if p w then wordWeight (fun a => c*φ a) w.val else 0) =
        c^n * (∑ w : SizeClass n m, if p w then wordWeight φ w.val else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · rw [wordWeight_scale,w.property.1]
    · rw [mul_zero]
  rw [H,mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem zeroRadius_scale (φ : ℤ → ℝ) (c : ℝ) (hc : c ≠ 0) (hz : ZeroRadius φ) :
    ZeroRadius (fun a => c*φ a) := by
  intro r hr H
  apply hz r hr
  have H' := H.mul_left c⁻¹
  apply H'.congr
  intro k
  rw [mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

theorem zeroRadius_one_nonsingleton (φ : ℤ → ℝ)
    (hnn : ∀ a, 0 ≤ φ a) (h0 : 0 < φ (-1)) (hz : ZeroRadius φ)
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < partitionZ φ (N t) m) :
    Tendsto (fun t => weightedPr φ (N t) m (fun w => singletonCount w = m-1)) atTop (𝓝 1) := by
  let c := (φ (-1))⁻¹
  have hc : 0 < c := inv_pos.mpr h0
  have hn : ∀ a, 0 ≤ c * φ a := fun a => mul_nonneg hc.le (hnn a)
  have he : c * φ (-1) = 1 := inv_mul_cancel₀ h0.ne'
  have hZ' (t : ℕ) : 0 < partitionZ (fun a => c * φ a) (N t) m := by
    rw [partitionZ_scale]
    exact mul_pos (pow_pos hc _) (hZ t)
  have H := zeroRadius_one_nonsingleton_normalized (fun a => c * φ a) hn he
    (zeroRadius_scale φ c hc.ne' hz) m hm N hN hZ'
  simpa only [weightedPr_scale φ c hc.ne'] using H

theorem weightedPr_le_one (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a)
    (n m : ℕ) (hZ : 0 < partitionZ φ n m) (p : SizeClass n m → Prop) :
    weightedPr φ n m p ≤ 1 := by
  classical
  unfold weightedPr
  rw [div_le_one hZ]
  apply Finset.sum_le_sum
  intro w _
  split_ifs
  · exact le_rfl
  · exact wordWeight_nonneg φ hnn w.val

theorem zeroRadius_one_giant_tree (φ : ℤ → ℝ)
    (hnn : ∀ a, 0 ≤ φ a) (h0 : 0 < φ (-1)) (hz : ZeroRadius φ)
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < partitionZ φ (N t) m) :
    Tendsto (fun t => weightedPr φ (N t) m (fun w =>
      singletonCount w = m-1 ∧ ∃! i : Fin m,
        treeAt (sizeBlocks w) i ≠ [-1] ∧
        (treeAt (sizeBlocks w) i).length = N t-m+1)) atTop (𝓝 1) := by
  apply (zeroRadius_one_nonsingleton φ hnn h0 hz m hm N hN hZ).congr'
  filter_upwards [hN.eventually_ge_atTop (m+1)] with t ht
  apply le_antisymm
  · apply weightedPr_mono φ hnn
    intro w H
    constructor
    · exact H
    · have hsmall : m < w.val.length := by rw [w.property.1]; omega
      simpa only [w.property.1] using unique_nonsingleton_length hsmall (sizeBlocks w) H
  · apply weightedPr_mono φ hnn
    exact fun _ h => h.1

end KiwiLean.Wave51_2
