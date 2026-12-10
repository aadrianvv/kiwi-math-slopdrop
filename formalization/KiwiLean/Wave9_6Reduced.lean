module

public import KiwiLean.Wave9_6Regularity

public section
namespace KiwiLean.Wave9_6
open Finset Finpartition Fintype SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (col : V → V → Fin 3) (hs : ∀ x y, col x y = col y x)

@[expose] def colourLayer (c : Fin 3) : SimpleGraph V where
  Adj x y := x ≠ y ∧ col x y = c
  symm := ⟨fun x y h => ⟨h.1.symm,(hs x y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (c : Fin 3) : DecidableRel (colourLayer col hs c).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ col x y = c))

private theorem density_sum {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (hd : Disjoint U W) :
    ∑ c : Fin 3, (colourLayer col hs c).edgeDensity U W = 1 := by
  simp only [edgeDensity_def,← sum_div,← Nat.cast_sum]
  apply (div_eq_one_iff_eq (mul_ne_zero (by exact_mod_cast hU.card_pos.ne')
    (by exact_mod_cast hW.card_pos.ne'))).mpr
  norm_cast
  rw [← card_product]
  have eq (c : Fin 3) : (colourLayer col hs c).interedges U W =
      (U ×ˢ W).filter (fun p => col p.1 p.2 = c) := by
    ext p
    rw [mem_interedges_iff,mem_filter,mem_product]
    change _ ∧ _ ∧ (_ ≠ _ ∧ _) ↔ _
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,hd.forall_ne_finset h.1.1 h.1.2,h.2⟩⟩
  simp_rw [eq]
  exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

private theorem dense_colour {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (hd : Disjoint U W) :
    ∃ c, (1:ℚ)/3 ≤ (colourLayer col hs c).edgeDensity U W := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
    (fun c _ => h c)
  rw [density_sum col hs hU hW hd] at hlt
  norm_num at hlt

/-- Select the first colour attaining density at least one third among the
uniform layers. Selection depends only on the unordered pair. -/
private noncomputable def denseChoices (ε : ℝ) (U W : Finset V) : Finset (Fin 3) := by
  classical
  exact univ.filter fun c => (colourLayer col hs c).IsUniform ε U W ∧
    (1:ℚ)/3 ≤ (colourLayer col hs c).edgeDensity U W

noncomputable def reducedColour (ε : ℝ) (U W : Finset V) : Option (Fin 3) := by
  classical
  exact if U≠W then if h : (denseChoices col hs ε U W).Nonempty then some ((denseChoices col hs ε U W).min' h) else none else none

theorem reducedColour_symm (ε : ℝ) (U W : Finset V) :
    reducedColour col hs ε U W = reducedColour col hs ε W U := by
  classical
  unfold reducedColour
  have eq : denseChoices col hs ε U W = denseChoices col hs ε W U := by
    ext c
    simp only [denseChoices,mem_filter,mem_univ,true_and]
    rw [edgeDensity_comm _ U W]
    exact and_congr_left fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [eq,ne_comm (a := U) (b := W)]


theorem reducedColour_sound {ε : ℝ} {U W : Finset V} {c : Fin 3}
    (h : reducedColour col hs ε U W = some c) :
    (colourLayer col hs c).IsUniform ε U W ∧ (1:ℚ)/3 ≤ (colourLayer col hs c).edgeDensity U W := by
  classical
  unfold reducedColour at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hchoices
  exact (Option.some.inj h) ▸ (mem_filter.mp (min'_mem _ hchoices)).2

variable [Fintype V]

/-- A single partition supplies a symmetric reduced colouring with at most
3εr(r−1) missing ordered off-diagonal pairs. -/
theorem reduced_missing {ε : ℝ} (P : Finpartition (univ : Finset V))
    (h : ∀ c, P.IsUniform (colourLayer col hs c) ε) :
    ((P.parts.offDiag.filter (fun p => reducedColour col hs ε p.1 p.2 = none)).card : ℝ)
      ≤ 3*((P.parts.card*(P.parts.card-1) : ℕ):ℝ)*ε := by
  classical
  let bad := fun c => P.nonUniforms (colourLayer col hs c) ε
  have sub : P.parts.offDiag.filter (fun p => reducedColour col hs ε p.1 p.2 = none) ⊆
      univ.biUnion bad := by
    rintro ⟨U,W⟩ hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨hu,hw,hd⟩ := mem_offDiag.mp hp
    obtain ⟨c,hc⟩ := dense_colour col hs (P.nonempty_of_mem_parts hu) (P.nonempty_of_mem_parts hw)
      (P.disjoint hu hw hd)
    refine mem_biUnion.mpr ⟨c,mem_univ _,(mk_mem_nonUniforms ..).mpr ⟨hu,hw,hd,?_⟩⟩
    intro hreg
    unfold reducedColour at hn
    simp only [ite_eq_left hd] at hn
    split at hn
    · contradiction
    · rename_i hbad
      exact hbad ⟨c,mem_filter.mpr ⟨mem_univ _,hreg,hc⟩⟩
  have b := (card_le_card sub).trans (card_biUnion_le ..)
  calc
    _ ≤ ∑ c : Fin 3, ((bad c).card : ℝ) := by exact_mod_cast b
    _ ≤ ∑ _ : Fin 3, ((P.parts.card*(P.parts.card-1) : ℕ):ℝ)*ε := sum_le_sum fun c _ => h c
    _ = _ := by simp; ring

#print axioms reduced_missing

omit [Fintype V] [DecidableEq V] in
private theorem trim_regular (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (he : 0 ≤ ε) (hle : ε ≤ 1/2) {U W A B : Finset V}
    (h : G.IsUniform ε U W) (hA : A ⊆ U) (hB : B ⊆ W)
    (hu : U.card ≤ 2*A.card) (hw : W.card ≤ 2*B.card) :
    G.IsUniform (2*ε) A B ∧ (G.edgeDensity U W : ℝ)-ε ≤ G.edgeDensity A B := by
  have hu' : (U.card : ℝ) ≤ 2*(A.card : ℝ) := by exact_mod_cast hu
  have hw' : (W.card : ℝ) ≤ 2*(B.card : ℝ) := by exact_mod_cast hw
  have ha : (U.card : ℝ)*ε ≤ A.card := by nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg U.card)]
  have hb : (W.card : ℝ)*ε ≤ B.card := by nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg W.card)]
  have hab := abs_lt.mp (h hA hB ha hb)
  refine ⟨?_,by linarith [hab.1]⟩
  intro S hS T hT hs ht
  have general := abs_lt.mp (h (hS.trans hA) (hT.trans hB)
    (by nlinarith [mul_le_mul_of_nonneg_right hu' he]) (by nlinarith [mul_le_mul_of_nonneg_right hw' he]))
  exact abs_lt.mpr ⟨by linarith [general.1,hab.2],by linarith [general.2,hab.1]⟩

/-- Equal trimmed clusters and a symmetric reduced edge colouring. The clusters
cover exactly r⌊N/r⌋ vertices; fewer than r vertices are exceptional. -/
theorem equal_cluster_reduction {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/2) (l m₀ : ℕ) :
    ∃ R N₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (col : V → V → Fin 3) (hs : ∀ x y, col x y = col y x),
      N₀ ≤ Fintype.card V → ∃ (P : Finpartition (univ : Finset V)) (m : ℕ)
        (cluster : Finset V → Finset V) (edge : Finset V → Finset V → Option (Fin 3)),
      l ≤ P.parts.card ∧ P.parts.card ≤ R ∧ m₀ ≤ m ∧
      (∀ U ∈ P.parts, cluster U ⊆ U ∧ (cluster U).card = m) ∧
      Fintype.card V - P.parts.card*m < P.parts.card ∧
      (∀ U W, edge U W = edge W U) ∧ (∀ U, edge U U = none) ∧
      ((P.parts.offDiag.filter fun p => edge p.1 p.2 = none).card : ℝ)
        ≤ 3*((P.parts.card*(P.parts.card-1) : ℕ):ℝ)*ε ∧
      ∀ U ∈ P.parts, ∀ W ∈ P.parts, ∀ c, edge U W = some c →
        (colourLayer col hs c).IsUniform (2*ε) (cluster U) (cluster W) ∧
        (1:ℝ)/3-ε ≤ (colourLayer col hs c).edgeDensity (cluster U) (cluster W) := by
  obtain ⟨R,N₀,reg⟩ := simultaneous_regularity he (by linarith) (max l 1)
  refine ⟨R,max N₀ (R*(max m₀ 1)),?_⟩
  intro V _ _ col hs hN
  classical
  obtain ⟨P,hP,hl,hR,hgood⟩ := reg V (colourLayer col hs) ((le_max_left ..).trans hN)
  let m := Fintype.card V / P.parts.card
  have hr : 0 < P.parts.card := lt_of_lt_of_le (by positivity : 0 < 1) ((le_max_right ..).trans hl)
  have hm : max m₀ 1 ≤ m := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [mul_comm]; exact (Nat.mul_le_mul_right _ hR).trans ((le_max_right ..).trans hN))
  have small (U : Finset V) (hu : U ∈ P.parts) : ∃ A ⊆ U, A.card = m :=
    exists_subset_card_eq (by simpa [m] using hP.average_le_card_part hu)
  let cluster (U : Finset V) := if hu : U ∈ P.parts then (small U hu).choose else ∅
  have spec (U : Finset V) (hu : U ∈ P.parts) : cluster U ⊆ U ∧ (cluster U).card=m := by
    simpa [cluster,hu] using (small U hu).choose_spec
  refine ⟨P,m,cluster,reducedColour col hs ε,(le_max_left ..).trans hl,hR,
    (le_max_left ..).trans hm,spec,?_,reducedColour_symm col hs ε,?_,reduced_missing col hs P hgood,?_⟩
  · rw [← Nat.mod_add_div (Fintype.card V) P.parts.card] at *
    exact by
      change Fintype.card V % P.parts.card + P.parts.card * m - P.parts.card * m < _
      simpa using Nat.mod_lt (Fintype.card V) hr
  · intro U; simp [reducedColour]
  · intro U hU W hW c hc
    obtain ⟨hu,hd⟩ := reducedColour_sound col hs hc
    have size (U : Finset V) (hU : U ∈ P.parts) : U.card ≤ 2*(cluster U).card := by
      have h : U.card ≤ m+1 := by simpa [m] using hP.card_part_le_average_add_one hU
      rw [(spec U hU).2]
      omega
    obtain ⟨hr,hd'⟩ := trim_regular _ he.le hle hu (spec U hU).1 (spec W hW).1 (size U hU) (size W hW)
    have hh := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at hh
    exact ⟨hr,(sub_le_sub_right hh _).trans hd'⟩

#print axioms equal_cluster_reduction
end KiwiLean.Wave9_6
