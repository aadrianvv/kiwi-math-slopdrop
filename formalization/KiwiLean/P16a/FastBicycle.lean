module

public import KiwiLean.P16a.ColorsThinning

/-! Dense bicycle extraction at a prescribed growth factor and depth. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle
noncomputable section

variable {ι V W C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- At each step we may erase one edge and retain the growth factor `ρ`.
Once the ball would exceed the ambient vertex bound, it yields a bicycle. -/
theorem many_bicycles_fast (a b : ι → V) (A : Finset ι) {v ℓ s : ℕ} {ρ : ℝ}
    (hv : (vertices a b A).card ≤ v) (hρ : 0 ≤ ρ) (hpow : (v : ℝ) < ρ^ℓ)
    (he : ρ * v + s ≤ (A.card : ℝ)) :
    ∃ T ⊆ A, (vertices a b T).card + s ≤ T.card ∧ T.card ≤ (4*ℓ+2)*s := by
  induction s generalizing A with
  | zero => exact ⟨∅,empty_subset _,by simp [vertices],by simp⟩
  | succ s ih =>
    rw [Nat.cast_succ] at he
    have hA : A.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
      (lt_of_lt_of_le (by positivity) he))
    have hd : ρ * (vertices a b A).card ≤ A.card :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hρ).trans
        ((le_add_of_nonneg_right (by positivity)).trans he)
    obtain ⟨H,hsub,hn,hex⟩ := dense_subfamily a b hA hρ hd
    rcases growth hn hρ hex ℓ with ⟨U,hu,hc,hbound⟩ | ⟨S,hs,P,_,hp⟩
    · obtain ⟨B,hb,hmin⟩ := minimal_bicycle a b hc
      obtain ⟨e,he'⟩ := card_pos.mp (Nat.zero_lt_of_lt hmin.excess)
      have hB := hb.trans (hu.trans hsub)
      have hdel : ((A.erase e).card : ℝ) + 1 = A.card := by
        exact_mod_cast card_erase_add_one (hB he')
      obtain ⟨T,ht,hgain,hcost⟩ := ih (A.erase e)
        ((card_le_card (vertices_mono a b (erase_subset _ _))).trans hv) (by linarith)
      refine ⟨B ∪ T,union_subset hB (ht.trans (erase_subset _ _)),?_,?_⟩
      · have := hmin.gain (T := T) he' (fun h => notMem_erase _ _ (ht h))
        omega
      · rw [Nat.mul_succ]
        have := (card_le_card hb).trans hbound
        have := card_union_le B T
        omega
    · have hvc := (card_le_card (hs.trans (vertices_mono a b hsub))).trans hv
      exact (hpow.not_ge (hp.trans (Nat.cast_le.mpr hvc))).elim

/-- Each pair becomes an edge between its two second endpoints. Lifting a
selected edge gives two labels while introducing at most one first endpoint. -/
theorem thin_endpoints_fast (E : Finset ι) (x : ι → V) (y : ι → W) (c : ι → C)
    {v w k r ℓ : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 8*(r:ℝ) ≤ colorBound E.card v k) :
    ∃ A ⊆ E, (A.image c).card ≤ 2 ∧
      (A.image x).card + (A.image y).card + r ≤ A.card ∧
      (A.card : ℝ) ≤ 8 * ((ℓ:ℝ)+1) * r := by
  obtain ⟨P,hP,hpair,hcolors,hgain⟩ := paired_colors E x c hv hk hx hc hn
  have hρ' : 0 ≤ ρ := by linarith
  have hp : (w:ℝ) < ρ ^ ℓ := by linarith [Nat.cast_nonneg (α := ℝ) w]
  have he : ρ * w + r ≤ (P.card : ℝ) := by
    linarith only [hw.trans hgain, hr.trans hgain, Nat.cast_nonneg (α := ℝ) P.card]
  have hy' : (vertices (fun p : ι × ι => y p.1) (fun p => y p.2) P).card ≤ w := by
    rw [← labels_image]
    exact (card_le_card (image_subset_image hP)).trans hy
  obtain ⟨Q,hq,hsize,hcost⟩ := many_bicycles_fast _ _ P hy' hρ' hp he
  have hsub : labels Q ⊆ labels P := vertices_mono _ _ hq
  have hp := hpair.subset hq
  refine ⟨labels Q,hsub.trans hP,(card_le_card (image_subset_image hsub)).trans hcolors,?_,?_⟩
  · rw [labels_image Q y, hp.count]
    have := hp.first_le
    omega
  · rw [hp.count, Nat.cast_mul, Nat.cast_ofNat]
    have hc' : (Q.card : ℝ) ≤ (4*(ℓ:ℝ)+2)*r := by exact_mod_cast hcost
    linarith only [hc',Nat.cast_nonneg (α := ℝ) r]

/-- A common reservoir and a color-dependent set of at most `L` additional
symbols absorb all later positions. Pay once for the reservoir and twice
for this latter bound. -/
theorem thin_supports_fast (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (R : Finset V) (tail : C → Finset V)
    {v w k s L ℓ : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hs : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ R ∪ tail (c i))
    (ht : ∀ j ∈ E.image c, (tail j).card ≤ L)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 8*((s + R.card + 2*L : ℕ):ℝ) ≤ colorBound E.card v k) :
    ∃ A ⊆ E, (A.biUnion P).card + s ≤ A.card ∧
      (A.card : ℝ) ≤ 8 * ((ℓ:ℝ)+1) * ((s + R.card + 2*L : ℕ):ℝ) := by
  obtain ⟨A,ha,hcolors,hgain,hcost⟩ := thin_endpoints_fast E x y c hv hk hx hy hc hn hρ hpow hw hr
  have hsub : A.biUnion P ⊆ (A.image x ∪ A.image y) ∪ R ∪ (A.image c).biUnion tail := by
    refine biUnion_subset.mpr fun i hi => (hs i (ha hi)).trans ?_
    refine union_subset_union (union_subset_union ?_ Subset.rfl) ?_
    · exact insert_subset (mem_union_left _ (mem_image_of_mem x hi))
        (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem y hi)))
    · exact fun _ h => mem_biUnion.mpr ⟨c i,mem_image_of_mem _ hi,h⟩
  have hb : ((A.image c).biUnion tail).card ≤ 2*L :=
    (card_biUnion_le_card_mul _ _ L fun j hj => ht j (image_subset_image ha hj)).trans
      (Nat.mul_le_mul_right L hcolors)
  refine ⟨A,ha,?_,hcost⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le (A.image x ∪ A.image y) R
  have := card_union_le (A.image x) (A.image y)
  omega

end
end KiwiLean.P16a
