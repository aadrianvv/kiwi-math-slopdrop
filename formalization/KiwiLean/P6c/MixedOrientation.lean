import KiwiLean.P6c.ReflectedFibers
import KiwiLean.P6c.MixedMargin

/-! A quantitative loss for mixed orientations. The exact weak-label count
uses Q = k+1 labels; the order-polynomial limit uses k in the denominator. -/
namespace KiwiLean.P6c
open Finset Filter Topology
noncomputable section

variable {A B V : Type} [DecidableEq A] [Fintype B]

/-- Every mixed leaf loses a whole mesh interval of q labels on this box. -/
theorem reflected_box_gap (N : B → Finset A) (D : Finset A) (H : Finset B)
    (hH : ∀ b ∈ H, (N b ∩ D).Nonempty ∧ (N b \ D).Nonempty)
    {n q Q : ℕ} (hn : 0 < n) (hB : Fintype.card B ≤ n)
    (hq : 0 < q) (hQ : Q = 4*n*q)
    (w : A → ℕ) (hw : ∀ a, q ≤ w a ∧ w a ≤ 2*q) :
    (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) * (Q:ℝ)^Fintype.card B ≤
      (fiberSize N Q w : ℝ) - (reflectedSize N D Q w : ℝ) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hQ' : (Q:ℝ) = 4*(n:ℝ)*q := by exact_mod_cast hQ
  have hp : (0:ℝ) < Q := by rw [hQ']; positivity
  have h2 : 2*q ≤ Q := by rw [hQ]; exact Nat.mul_le_mul_right q (by omega)
  have he₁ : (q:ℝ)/Q = 1/(4*(n:ℝ)) := by rw [hQ']; field_simp
  have he₂ : ((2*q:ℕ):ℝ)/Q = 2/(4*(n:ℝ)) := by rw [hQ']; push_cast; field_simp
  let R (b : B) := ((Q-(N b).sup w:ℕ):ℝ) / Q
  let M (b : B) := ((Q-(N b ∩ D).sup w-(N b \ D).sup w:ℕ):ℝ) / Q
  have hRlo (b : B) : 1-2/(4*(n:ℝ)) ≤ R b := by
    have hu : (N b).sup w ≤ 2*q := Finset.sup_le fun a _ ↦ (hw a).2
    dsimp only [R]
    rw [← he₂,← div_self hp.ne',← sub_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    rw [Nat.cast_sub (hu.trans h2)]
    exact sub_le_sub_left (Nat.cast_le.mpr hu) _
  have hRhi (b : B) : R b ≤ 1 :=
    (div_le_one hp).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hMlo (b : B) : 0 ≤ M b := by dsimp only [M]; positivity
  have hMhi (b : B) : M b ≤ R b := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hp.le
    rw [split_label_sup (N b) D w]
    omega
  have hloss (b : B) (hb : b ∈ H) : M b ≤ R b-1/(4*(n:ℝ)) := by
    obtain ⟨⟨a,ha⟩,⟨a',ha'⟩⟩ := hH b hb
    have h₁ : q ≤ (N b ∩ D).sup w := (hw a).1.trans (Finset.le_sup ha)
    have h₂ : q ≤ (N b \ D).sup w := (hw a').1.trans (Finset.le_sup ha')
    have hu : (N b).sup w ≤ 2*q := Finset.sup_le fun x _ ↦ (hw x).2
    have h4 : 4*q ≤ Q := by rw [hQ]; exact Nat.mul_le_mul_right q (by omega)
    have he : Q-(N b ∩ D).sup w-(N b \ D).sup w+q ≤ Q-(N b).sup w := by
      rw [split_label_sup (N b) D w] at hu ⊢
      omega
    dsimp only [R,M]
    rw [← he₁,← sub_div]
    apply div_le_div_of_nonneg_right _ hp.le
    apply le_sub_iff_add_le.mpr
    exact_mod_cast he
  have h := mixed_box_product_gap H n hn hB R M hRlo hRhi hMlo hMhi hloss
  simp only [R,M,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    ← Nat.cast_prod,← sub_div] at h
  exact (le_div_iff₀ (pow_pos hp (Fintype.card B))).mp h

variable [Fintype A]

/-- Sum the box estimate over q^r choices, and use nonnegativity elsewhere. -/
theorem reflected_sum_gap (N : B → Finset A) (D : Finset A) (H : Finset B)
    (hH : ∀ b ∈ H, (N b ∩ D).Nonempty ∧ (N b \ D).Nonempty)
    {n q Q : ℕ} (hn : 0 < n) (hB : Fintype.card B ≤ n)
    (hq : 0 < q) (hQ : Q = 4*n*q) :
    (q:ℝ)^Fintype.card A * ((H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) * (Q:ℝ)^Fintype.card B) ≤
      ((∑ f : A → Fin Q, fiberSize N Q (fun a ↦ (f a).val) : ℕ):ℝ) -
      ((∑ f : A → Fin Q, reflectedSize N D Q (fun a ↦ (f a).val) : ℕ):ℝ) := by
  classical
  have h2 : 2*q ≤ Q := by rw [hQ]; exact Nat.mul_le_mul_right q (by omega)
  let box (v : A → Fin q) (a : A) : Fin Q :=
    ⟨q+(v a).val,by have := (v a).isLt; omega⟩
  have inj : Function.Injective box := by
    intro v v' h
    funext a
    apply Fin.ext
    have hh := congrArg Fin.val (congrFun h a)
    dsimp only [box] at hh
    omega
  let S := univ.image box
  have hcard : S.card = q^Fintype.card A := by
    rw [show S = univ.image box from rfl,Finset.card_image_of_injective _ inj,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  let Δ (f : A → Fin Q) := (fiberSize N Q (fun a ↦ (f a).val) : ℝ) -
    (reflectedSize N D Q (fun a ↦ (f a).val) : ℝ)
  let C := (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) * (Q:ℝ)^Fintype.card B
  have gap (f : A → Fin Q) (hf : f ∈ S) : C ≤ Δ f := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
    apply reflected_box_gap N D H hH hn hB hq hQ
    intro a
    have := (v a).isLt
    dsimp only [box]
    omega
  calc
    _ = ∑ _ ∈ S, C := by rw [Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_pow]
    _ ≤ ∑ f ∈ S, Δ f := Finset.sum_le_sum gap
    _ ≤ ∑ f, Δ f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun f _ _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr
        (reflectedSize_le N D Q (fun a ↦ (f a).val))))
    _ = _ := by simp only [Δ,Finset.sum_sub_distrib,Nat.cast_sum]

private theorem mesh_scale {n q k r t : ℕ} (hn : 0 < n) (hn' : n = r+t)
    (hQ : k+1 = 4*n*q) {C : ℝ} (hc : 0 ≤ C) :
    C / (4*(n:ℝ))^r * (k:ℝ)^n ≤ (q:ℝ)^r * (C * ((k+1:ℕ):ℝ)^t) := by
  have he : ((k+1:ℕ):ℝ) = 4*(n:ℝ)*q := by exact_mod_cast hQ
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ C / (4*(n:ℝ))^r * ((k+1:ℕ):ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (Nat.le_succ k)) _) (by positivity)
    _ = _ := by
      have hh : ((k+1:ℕ):ℝ)^n = ((k+1:ℕ):ℝ)^r * ((k+1:ℕ):ℝ)^t := by
        rw [hn',pow_add]
      have hm : (4*(n:ℝ)*q)^r = (4*(n:ℝ))^r * (q:ℝ)^r := mul_pow _ _ _
      rw [hh,he,hm,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      ring

variable [DecidableEq B] [Fintype V] [DecidableEq V] [PartialOrder V]

/-- Finite loss in normalized *actual* extension count. H may be any
set of leaves with a neighbor on each side, not necessarily common to all. -/
theorem mixed_orientation_loss (e : (A ⊕ B) ≃ V) (N : B → Finset A) (D : Finset A)
    (hL : ∀ b, ∀ a ∈ N b, a ∈ D → e (.inl a) ≤ e (.inr b))
    (hU : ∀ b, ∀ a ∈ N b, a ∉ D → e (.inr b) ≤ e (.inl a))
    (H : Finset B) (hH : ∀ b ∈ H, (N b ∩ D).Nonempty ∧ (N b \ D).Nonempty)
    (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    (KiwiLean.P6a.extensions V:ℝ)/n.factorial +
      (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) / (4*(n:ℝ))^Fintype.card A ≤
      (layerExtensionCount N:ℝ)/n.factorial := by
  classical
  let n := Fintype.card V
  have he : n = Fintype.card A + Fintype.card B :=
    (Fintype.card_congr e).symm.trans Fintype.card_sum
  have hB : Fintype.card B ≤ n := by omega
  let C := (H.card:ℝ)/(2*(4*(n:ℝ)+H.card))
  let δ := C/(4*(n:ℝ))^Fintype.card A
  let step (q : ℕ) := 4*n*q-1
  have hn₀ : 0 < n := hn
  have ht : Tendsto step atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b+1)] with q hq
    have := Nat.mul_le_mul_right q (show 1 ≤ 4*n by omega)
    dsimp only [step]
    omega
  let Z (k : ℕ) := ∑ f : A → Fin (k+1), fiberSize N (k+1) (fun a ↦ (f a).val)
  have hz : Tendsto (fun k : ℕ ↦ (Z k:ℝ)/(k:ℝ)^n) atTop
      (𝓝 ((layerExtensionCount N:ℝ)/n.factorial)) := by
    dsimp only [n]
    rw [← Fintype.card_congr e]
    exact two_layer_extension_limit N
  refine le_of_tendsto_of_tendsto
    (((KiwiLean.P6a.orders_limit V).comp ht).add (tendsto_const_nhds (x := δ)))
    (hz.comp ht) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  let k := step q
  have hbig := Nat.mul_le_mul_right q (show 4 ≤ 4*n by omega)
  have hQ : k+1 = 4*n*q := by dsimp only [k,step]; omega
  have hk : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h₁ := mesh_scale hn₀ he hQ (show 0 ≤ C by dsimp only [C]; positivity)
  have h₂ := reflected_sum_gap N D H hH hn₀ hB hq hQ
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr (reflected_orders_le e N D hL hU k)
  change ((KiwiLean.P6a.orders V k).card:ℝ)/(k:ℝ)^n + δ ≤ (Z k:ℝ)/(k:ℝ)^n
  rw [add_comm,← le_sub_iff_add_le,← sub_div]
  exact (le_div_iff₀ (pow_pos hk' n)).mpr
    ((h₁.trans h₂).trans (sub_le_sub_left h₃ _))

#print axioms mixed_orientation_loss
end
end KiwiLean.P6c
