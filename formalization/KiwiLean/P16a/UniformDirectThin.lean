module

public import KiwiLean.P16a.UniformDirectBuckets
public import KiwiLean.P16a.UniformDirectBins

/-! Uniform deterministic thinning with a growing number of positions.
Only the colors that occur are counted. -/

@[expose] public section
namespace KiwiLean.P16a.Uniform
open Finset Real Profile

variable {ι : Type} {n J : ℕ} {b θ δ X Y : ℝ} {E : Finset ι}
    {P : ι → Finset ℕ} {x y : ι → ℕ} {p : ι → Fin J → ℕ}

private lemma image_bound {u : ℝ} (h : ∀ i ∈ E, 1 ≤ x i ∧ (x i:ℝ) ≤ u) :
    (E.image x).card ≤ ⌊u⌋₊ := by
  have hs : E.image x ⊆ Icc 1 ⌊u⌋₊ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨(h i hi).1,Nat.le_floor (h i hi).2⟩
  simpa [Nat.card_Icc] using card_le_card hs

lemma color_count (h : Scale n δ) (hJ : (J:ℝ) ≤ log n) (hθ : θ ≤ 1) (hb : 0 < b)
    (ht : ∀ i ∈ E, Pieces n b (θ-10*δ) (P i) (x i) (y i) (p i))
    (hxy : Y ≤ X) (hxθ : X ≤ θ-10*δ)
    (hx : ∀ i ∈ E, X ≤ max (weight n (x i)) b)
    (hy : ∀ i ∈ E, Y ≤ max (weight n (y i)) b)
    (hc : ∀ i ∈ E, thinningCost univ (fun j => weight n (p i j))
      (weight n (x i)) (weight n (y i)) (b-3*δ) ≤ θ-10*δ) :
    ((E.image fun i j => bucket ⌊(n:ℝ)^b⌋₊ (p i j)).card:ℝ) ≤
      (n:ℝ)^(θ-9*δ-(X+Y)/2) := by
  rw [show θ-9*δ-(X+Y)/2 = δ + (θ-10*δ-(X+Y)/2) by ring, rpow_add h.pos,h.power]
  apply count_colors h.log_one le_rfl h.exp_le hJ (rpow_pos_of_pos h.pos _)
  · intro c hmem j
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    have hu := ((ht i hi).p_le j).trans ((ht i hi).y_le.trans (ht i hi).x_le)
    have hz := (weight_le_iff h.base ((ht i hi).p_pos j)).mp
      (hu.trans (by linarith only [hθ,h.delta] : θ-10*δ ≤ 1))
    rw [rpow_one] at hz
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.cast_le.mp hz))
  · intro c hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    exact bucket_product h hb (ht i hi) (hx i hi) (hy i hi) hxθ (hxy.trans hxθ) (hc i hi)

/-- Uniform thinning for a profile with a fixed pair of endpoint bins. -/
theorem thin [DecidableEq ι] (h : Scale n δ) (hJ : (J:ℝ) ≤ log n) (hθ : θ ≤ 1)
    (hb : 0 < b) (he : (n:ℝ)^(θ-2*δ) ≤ E.card)
    (ht : ∀ i ∈ E, Pieces n b (θ-10*δ) (P i) (x i) (y i) (p i))
    (hyb : b ≤ Y) (hxy : Y ≤ X) (hxθ : X ≤ θ-10*δ)
    (hx : ∀ i ∈ E, X ≤ max (weight n (x i)) b ∧ (x i:ℝ) ≤ (n:ℝ)^(X+2*δ))
    (hy : ∀ i ∈ E, Y ≤ max (weight n (y i)) b ∧ (y i:ℝ) ≤ (n:ℝ)^(Y+2*δ))
    (hc : ∀ i ∈ E, thinningCost univ (fun j => weight n (p i j))
      (weight n (x i)) (weight n (y i)) (b-3*δ) ≤ θ-10*δ) :
    ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧
      (A.card:ℝ) ≤ (n:ℝ)^(b+5*δ) := by
  let v := ⌊(n:ℝ)^(X+2*δ)⌋₊
  let w := ⌊(n:ℝ)^(Y+2*δ)⌋₊
  let L := ⌊(n:ℝ)^b⌋₊
  let R := Icc 1 L
  let c (i : ι) (j : Fin J) := bucket L (p i j)
  let k := (E.image c).card
  have hδ := h.delta
  have hL : 0 < L := Nat.floor_pos.mpr (one_le_rpow h.one hb.le)
  have hv : 0 < v := Nat.floor_pos.mpr (one_le_rpow h.one (by linarith : 0 ≤ X+2*δ))
  have hw : 0 < w := Nat.floor_pos.mpr (one_le_rpow h.one (by linarith : 0 ≤ Y+2*δ))
  have hne := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp ((rpow_pos_of_pos h.pos _).trans_le he))
  have hk : 0 < k := card_pos.mpr (hne.image c)
  have hx' : (E.image x).card ≤ v := image_bound fun i hi => ⟨(ht i hi).x_pos,(hx i hi).2⟩
  have hy' : (E.image y).card ≤ w := image_bound fun i hi => ⟨(ht i hi).y_pos,(hy i hi).2⟩
  have hv' : (v:ℝ) ≤ (n:ℝ)^(X+2*δ) := Nat.floor_le (rpow_pos_of_pos h.pos _).le
  have hw' : (w:ℝ) ≤ (n:ℝ)^(Y+2*δ) := Nat.floor_le (rpow_pos_of_pos h.pos _).le
  have hk' : (k:ℝ) ≤ (n:ℝ)^(θ-9*δ-(X+Y)/2) :=
    color_count h hJ hθ hb ht hxy hxθ (fun i hi => (hx i hi).1) (fun i hi => (hy i hi).1) hc
  have h4 : 4 ≤ (n:ℝ)^(2*δ) := by linarith only [h.small.sixteen]
  have he' : 4*v ≤ E.card := by
    have hu := mul_le_mul h4 hv' (Nat.cast_nonneg _) (rpow_pos_of_pos h.pos _).le
    rw [← rpow_add h.pos] at hu
    exact_mod_cast hu.trans ((rpow_le_rpow_of_exponent_le h.one
      (by linarith only [hδ,hxθ] : 2*δ + (X+2*δ) ≤ θ-2*δ)).trans he)
  have hcol : (n:ℝ)^(Y+2*(2*δ)) ≤ colorBound E.card v k := by
    apply h.small.color_lower (F := θ-9*δ-(X+Y)/2) (η := 9*δ) (by positivity)
      (by push_cast; linarith) hxy (by linarith) he hv' _ hv hk
    simpa using hk'
  have hcw : 4*(w:ℝ) ≤ colorBound E.card v k := by
    apply le_trans _ hcol
    rw [show Y+2*(2*δ) = 2*δ+(Y+2*δ) by ring, rpow_add h.pos]
    exact mul_le_mul h4 hw' (Nat.cast_nonneg _) (rpow_pos_of_pos h.pos _).le
  have hcr : 8*((L + R.card + 2*(Fintype.card (Fin J)*L) : ℕ):ℝ) ≤
      colorBound E.card v k := by
    have hu : (L:ℝ) ≤ (n:ℝ)^b := Nat.floor_le (rpow_pos_of_pos h.pos _).le
    have hr : R.card = L := by simp [R,Nat.card_Icc]
    rw [hr,Fintype.card_fin]
    push_cast
    apply le_trans _ hcol
    calc
      _ = 16*((J:ℝ)+1)*L := by ring
      _ ≤ (n:ℝ)^(2*δ) * (n:ℝ)^b :=
        mul_le_mul (h.power_slots hJ) hu (Nat.cast_nonneg _) (rpow_pos_of_pos h.pos _).le
      _ ≤ _ := by
        rw [← rpow_add h.pos]
        exact rpow_le_rpow_of_exponent_le h.one (by linarith only [hδ,hyb])
  have hs (i : ι) (hi : i ∈ E) : P i ⊆ {x i,y i} ∪ R ∪ pool L (c i) :=
    (ht i hi).cover.trans (union_subset_union Subset.rfl (pool_cover hL (p i) (ht i hi).p_pos))
  obtain ⟨A,hA,hgain,hsize⟩ := thin_supports E x y c P R (pool L) hv hk hx' hy' le_rfl he' hs
    (fun z _ => pool_card L z) hcw hcr
  refine ⟨A,hA,hgain,hsize.trans ((h.large hJ).cost b hw ?_)⟩
  exact hw'.trans ((rpow_le_rpow_of_exponent_le h.one
    (by linarith only [hxy,hxθ,hθ,hδ] : Y+2*δ ≤ 1)).trans_eq (rpow_one _))

end KiwiLean.P16a.Uniform
