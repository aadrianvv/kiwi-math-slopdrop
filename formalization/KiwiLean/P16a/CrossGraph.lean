module

public import KiwiLean.P16a.ColorsThinning
public import KiwiLean.P16a.Forest

/-! Extract supports at the crossover scale using the logarithm of the
ratio of available labels to the desired excess. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle Real

variable {ι V C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq C]

/-- The extra ten units of excess per S pay for two color reservoirs.
The parameter N may count labels before pairing. -/
private theorem cross_forest (E : Finset ι) (x y : ι → V) {S N : ℕ}
    (hs : 0 < S) (hv : (vertices x y E).card ≤ E.card/2)
    (hn : 100*S ≤ E.card) (hN : E.card ≤ N) :
    ∃ B ⊆ E, (vertices x y B).card + 11*S ≤ B.card ∧
      (B.card:ℝ) ≤ 22000*S*log (2+(N:ℝ)/S) := by
  let u := E.card/2
  have hu : 4*(11*S) ≤ u := by unfold u; omega
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨B,hB,hgain,hsize⟩ :=
    forest_excess x y E (by positivity) hu hv (by unfold u; omega)
  refine ⟨B,hB,hgain,hsize.trans ?_⟩
  rw [div_self hu'.ne',Nat.cast_mul,Nat.cast_ofNat]
  have h₁ : (u:ℝ) ≤ N := Nat.cast_le.mpr (by unfold u; omega)
  have h₂ : (S:ℝ) ≤ 11*S := by linarith only [Nat.cast_nonneg (α := ℝ) S]
  rw [show 1000*(11*(S:ℝ))*(1+1) = 22000*S by ring]
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add_right (div_le_div₀ (by positivity) h₁ (by positivity) h₂) _)) (by positivity)

/-- After pairing at the first endpoints, find excess on the graph of
second endpoints, then lift each pair to its two labels. -/
theorem cross_colored (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (tail : C → Finset V)
    {v w k S : ℕ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hsup : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ tail (c i))
    (hs : 0 < S) (ht : ∀ j ∈ E.image c, (tail j).card ≤ 5*S)
    (hw : 10000*(w+(S:ℝ)) ≤ colorBound E.card v k) :
    ∃ A ⊆ E, (A.biUnion P).card+S ≤ A.card ∧
      (A.card:ℝ) ≤ 10^6 * S * log (2+(E.card:ℝ)/S) := by
  obtain ⟨Q,hQ,hpair,hcolors,hgain⟩ := paired_colors E x c hv hk hx hc hn
  have he : 10000*(w+S) ≤ 2*Q.card := by exact_mod_cast hw.trans hgain
  have hy' : (vertices (fun p : ι × ι => y p.1) (fun p => y p.2) Q).card ≤ Q.card/2 := by
    rw [← labels_image]
    have := (card_le_card (image_subset_image hQ)).trans hy
    omega
  have hN : Q.card ≤ E.card := by
    have := card_le_card hQ
    rw [hpair.count] at this
    omega
  obtain ⟨B,hb,hb₁,hb₂⟩ := cross_forest Q _ _ hs hy' (by omega) hN
  let A := labels B
  have hsub : A ⊆ labels Q := vertices_mono _ _ hb
  have ha := hsub.trans hQ
  have hp := hpair.subset hb
  have hcol := (card_le_card (image_subset_image hsub)).trans hcolors
  have hu : A.biUnion P ⊆ (A.image x ∪ A.image y) ∪ (A.image c).biUnion tail := by
    refine biUnion_subset.mpr fun i hi => (hsup i (ha hi)).trans (union_subset_union ?_ ?_)
    · exact insert_subset (mem_union_left _ (mem_image_of_mem x hi))
        (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem y hi)))
    · exact fun _ h => mem_biUnion.mpr ⟨c i,mem_image_of_mem _ hi,h⟩
  have ht' : ((A.image c).biUnion tail).card ≤ 2*(5*S) :=
    (card_biUnion_le_card_mul _ _ (5*S) fun j hj => ht j (image_subset_image ha hj)).trans
      (Nat.mul_le_mul_right _ hcol)
  refine ⟨A,ha,?_,?_⟩
  · have hh := ((card_le_card hu).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_union_le _ _) ht')
    rw [labels_image B y] at hh
    have := hp.first_le
    have := hp.count
    unfold A at *
    omega
  · have hlog : 0 ≤ log (2+(E.card:ℝ)/S) :=
      log_nonneg (by linarith [show 0 ≤ (E.card:ℝ)/S by positivity])
    unfold A
    rw [hp.count,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hb₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) S) hlog]

/-- A common reservoir needs no pairing when the endpoints already
form a graph with at least twice as many edges as vertices. -/
theorem cross_uncolored (E : Finset ι) (x y : ι → V) (P : ι → Finset V) (T : Finset V)
    {S : ℕ} (hsup : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ T)
    (hs : 0 < S) (ht : T.card ≤ S) (hv : (vertices x y E).card ≤ E.card/2)
    (hn : 100*S ≤ E.card) :
    ∃ A ⊆ E, (A.biUnion P).card+S ≤ A.card ∧
      (A.card:ℝ) ≤ 10^6 * S * log (2+(E.card:ℝ)/S) := by
  obtain ⟨A,ha,hgain,hsize⟩ := cross_forest E x y hs hv hn le_rfl
  have hu : A.biUnion P ⊆ vertices x y A ∪ T := by
    refine biUnion_subset.mpr fun i hi => (hsup i (ha hi)).trans (union_subset_union ?_ Subset.rfl)
    exact insert_subset (mem_union_left _ (mem_image_of_mem x hi))
      (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem y hi)))
  have hh := (card_le_card hu).trans (card_union_le _ _)
  have hlog : 0 ≤ log (2+(E.card:ℝ)/S) :=
    log_nonneg (by linarith [show 0 ≤ (E.card:ℝ)/S by positivity])
  exact ⟨A,ha,by omega,hsize.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) hlog)⟩

end KiwiLean.P16a
