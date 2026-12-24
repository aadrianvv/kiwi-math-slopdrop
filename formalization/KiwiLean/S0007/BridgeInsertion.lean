import KiwiLean.S0007.SpanningSwitch
import KiwiLean.S0007.ComponentResistances

/-! A graph-level version of the corridor-subdivision argument in S0007 §3:
inserting a middle network between the two old sides preserves within-side
effective resistances, increases every old cross resistance by 1+R_middle,
and changes the degree volume by precisely vol_middle+2. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

lemma join_unit_degree_left (A : Network V) (B : Network W) (p : V) (q : W) (i : V) :
    degreeMass (unitJoin A B p q) (.inl i) = degreeMass A i+Cut.cutDelta p i := by
  unfold degreeMass
  rw [Fintype.sum_sum_type]
  change (∑ j, A.c i j)+(∑ j : W, if i=p ∧ j=q then (1:ℝ) else 0)=_
  by_cases h : i=p <;> simp [Cut.cutDelta,h]

lemma join_unit_degree_right (A : Network V) (B : Network W) (p : V) (q : W) (j : W) :
    degreeMass (unitJoin A B p q) (.inr j) = degreeMass B j+Cut.cutDelta q j := by
  unfold degreeMass
  rw [Fintype.sum_sum_type]
  change (∑ i : V, if j=q ∧ i=p then (1:ℝ) else 0)+(∑ i, B.c j i)=_
  by_cases h : j=q <;> simp [Cut.cutDelta,h,add_comm]

lemma join_unit_volume (A : Network V) (B : Network W) (p : V) (q : W) :
    volume (unitJoin A B p q) = volume A+volume B+2 := by
  unfold volume weightMass
  rw [Fintype.sum_sum_type]
  simp only [join_unit_degree_left,join_unit_degree_right,Finset.sum_add_distrib]
  simp [Cut.cutDelta]
  ring

def oldEmbed (U : Type*) : (V⊕W) ↪ ((V⊕U)⊕W) :=
  (Function.Embedding.inl : V ↪ V⊕U).sumMap (Function.Embedding.refl W)

def insertMiddle (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) : Network ((V⊕U)⊕W) :=
  unitJoin (unitJoin A P p u) B (.inr v) q

lemma inserted_cross (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) (i : V) (j : W) :
    resistance (insertMiddle A B P p q u v) (.inl (.inl i)) (.inr j) =
       resistance (unitJoin A B p q) (.inl i) (.inr j) + (1+resistance P u v) := by
  unfold insertMiddle unitJoin
  rw [join_resistance_cross,join_resistance_cross,join_resistance_cross]
  ring

lemma inserted_degree_old (A : Network V) (B : Network W) (P : Network U) (p : V) (q : W)
    (u v : U) (i : V⊕W) :
    degreeMass (insertMiddle A B P p q u v) (oldEmbed U i) =
    degreeMass (unitJoin A B p q) i := by
  rcases i with i|j
  · change degreeMass (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inl (.inl i))=_
    rw [join_unit_degree_left,join_unit_degree_left,join_unit_degree_left]
    simp [Cut.cutDelta]
  · change degreeMass (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inr j)=_
    rw [join_unit_degree_right,join_unit_degree_right]

lemma weightSum_embeds {X Y : Type*} [Fintype X] [Fintype Y] (e : X ↪ Y)
    (d : X → ℝ) (D : Y → ℝ) (R : Y → Y → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hR : ∀ i j, 0 ≤ R i j) (he : ∀ i, D (e i)=d i) :
    weightedNumerator d (fun i j ↦ R (e i) (e j)) ≤ weightedNumerator D R := by
  classical
  have monotoneSum (f : Y → ℝ) (hf : ∀ j, 0 ≤ f j) :
      ∑ i, f (e i) ≤ ∑ j, f j := by
    calc
      _ = ∑ j ∈ univ.map e, f j := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hf j)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold weightSum
  simp_rw [← he]
  exact (Finset.sum_le_sum fun i _ ↦ monotoneSum (fun j ↦ D (e i)*D j*R (e i) j)
    (fun j ↦ mul_nonneg (mul_nonneg (hD _) (hD _)) (hR _ _))).trans
      (monotoneSum (fun i ↦ ∑ j, D i*D j*R i j) (fun i ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hD _) (hD _)) (hR _ _)))

/-- The normalized cost comparison with no free resistance hypotheses.
For a path on r vertices the added volume is 2r and old cross-pair gain r. -/
theorem insert_middle_lower (A : Network V) (B : Network W) (P : Network U)
    (p : V) (q : W) (u v : U) (s : V⊕W) (t : (V⊕U)⊕W) :
    let J := unitJoin A B p q
    let C := insertMiddle A B P p q u v
    let L := leftVertices V W
    let κ := 1+resistance P u v
    (volume J*randomTarget J s + κ*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ) /
      (volume J+volume P+2) ≤ randomTarget C t := by
  let : Nontrivial (V⊕W) := ⟨⟨.inl p,.inr q,by simp⟩⟩
  let : Nontrivial ((V⊕U)⊕W) := ⟨⟨.inl (.inl p),.inr q,by simp⟩⟩
  let J := unitJoin A B p q
  let C := insertMiddle A B P p q u v
  let L := leftVertices V W
  let κ := 1+resistance P u v
  let e := (oldEmbed U : (V⊕W) ↪ ((V⊕U)⊕W))
  let R := fun i j ↦ resistance C (e i) (e j)
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith [resistance_nonneg P u v]
  have hcross (i : V) (j : W) : R (.inl i) (.inr j) = resistance J (.inl i) (.inr j)+κ :=
    inserted_cross A B P p q u v i j
  have hrev (i j : V⊕W) : R i j = R j i := resistance_symm C _ _
  have hmono (i j : V⊕W) : resistance J i j ≤ R i j := by
    rcases i with i|i <;> rcases j with j|j
    · change _ ≤ resistance (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inl (.inl i)) (.inl (.inl j))
      simp only [unitJoin,J,join_resistance_left]; rfl
    · rw [hcross]; linarith only [hκ]
    · rw [hrev,resistance_symm J,hcross]; linarith only [hκ]
    · change _ ≤ resistance (unitJoin (unitJoin A P p u) B (Sum.inr v) q) (.inr i) (.inr j)
      simp only [unitJoin,J,join_resistance_right]; rfl
  have c1 : ∀ i∈L, ∀ j∈Lᶜ, resistance J i j+κ ≤ R i j := by
    rintro (i|i) hi (j|j) hj
    · simp [L,leftVertices] at hj
    · exact (hcross i j).ge
    · simp [L,leftVertices] at hi
    · simp [L,leftVertices] at hi
  have c2 : ∀ j∈Lᶜ, ∀ i∈L, resistance J j i+κ ≤ R j i := by
    intro j hj i hi
    rw [hrev,resistance_symm J]
    exact c1 i hi j hj
  have localBound := cross_loss L Lᶜ κ disjoint_compl_right (degreeMass_nonneg J)
    (fun i j ↦ mul_le_mul_of_nonneg_left (hmono i j)
      (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))) c1 c2
  have hlarge := weightSum_embeds e (degreeMass J) (degreeMass C) (resistance C)
    (degreeMass_nonneg C) (resistance_nonneg C) (inserted_degree_old A B P p q u v)
  change weightedNumerator (degreeMass J) R ≤ _ at hlarge
  have hvol : volume C=volume J+volume P+2 := by
    simp [C,J,insertMiddle,join_unit_volume]; ring
  have hbase : volume J*randomTarget J s=weightedNumerator (degreeMass J) (resistance J) := by
    rw [kemeny_eq_weighted_resistance,weightedK]
    change volume J * (_ / volume J)=_
    field_simp [(volume_pos J).ne']
  change (volume J*randomTarget J s+κ*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ) /
    (volume J+volume P+2) ≤ randomTarget C t
  rw [← hvol,hbase,kemeny_eq_weighted_resistance,weightedK]
  exact div_le_div_of_nonneg_right (by linarith only [localBound,hlarge]) (volume_pos C).le

#print axioms insert_middle_lower
end KiwiLean.S0007.Electrical
