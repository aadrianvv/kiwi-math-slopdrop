module

public import KiwiLean.P6a.PathBasic
public import KiwiLean.P6a.Mismatch

/-! A quantitative induced-path removal lemma for the complement.
Assign a pivot's nonneighbors to one part, or isolate the pivot when
that part is small or the pivot occurs in many bad paths. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

namespace PathRemoval
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private def ends (v : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj v p.1 ∧ ¬ G.Adj v p.2 ∧ ¬ G.Adj p.1 p.2

private def centers (v : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v

private def score (v : V) : ℝ := (centers G v).card + 2 * ((ends G v).card : ℝ)

private lemma score_nonneg (v : V) : 0 ≤ score G v := by
  unfold score
  positivity

private lemma score_total : ∑ v, score G v = 3 * ((badPaths G).card : ℝ) := by
  have he : ∑ v, ((ends G v).card : ℝ) = (badPaths G).card := by
    simp only [ends,badPaths,← sum_boole,Fintype.sum_prod_type]
  have hc : ∑ v, ((centers G v).card : ℝ) = (badPaths G).card := by
    simp only [centers,badPaths,← sum_boole,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  unfold score
  rw [sum_add_distrib,← mul_sum,he,hc]
  ring

variable [DecidableEq V]

private def blockCost (S P : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter fun p =>
    (p.1 ∈ P ∧ p.2 ∈ P ∧ G.Adj p.1 p.2) ∨
    (p.1 ∈ P ∧ p.2 ∉ P ∧ ¬ G.Adj p.1 p.2) ∨
    (p.1 ∉ P ∧ p.2 ∈ P ∧ ¬ G.Adj p.1 p.2)

private def part (S : Finset V) (v : V) : Finset V :=
  S.filter fun x => ¬ G.Adj v x

private lemma pivot_cost (S : Finset V) (v : V) :
    ((blockCost G S (part G S v)).card : ℝ) ≤ score G v := by
  have hsub : blockCost G S (part G S v) ⊆
      centers G v ∪ (ends G v ∪ (ends G v).image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,h⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [part,mem_filter,hx,hy,true_and,not_not] at h
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₃,fun h => h₁ h.symm,fun h => h₂ h.symm⟩)
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,x),?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_univ _,h₂,h₁,fun h => h₃ h.symm⟩
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₁,h₂,h₃⟩))
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  unfold score
  rw [two_mul]
  exact_mod_cast hc

omit [Fintype V] in
private lemma isolate_cost (S : Finset V) (v : V) :
    (blockCost G S {v}).card ≤ 2 * (part G S v).card := by
  have hsub : blockCost G S {v} ⊆ ({v} ×ˢ part G S v) ∪ (part G S v ×ˢ {v}) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,h⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    simp only [mem_singleton] at h
    rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,_,h⟩ | ⟨_,rfl,hbad⟩
    · exact (h.ne rfl).elim
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hy,h⟩⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨hx,fun h' => hbad h'.symm⟩,mem_singleton_self _⟩)
  simpa only [card_product,card_singleton,mul_one,one_mul,two_mul] using
    (card_le_card hsub).trans (card_union_le _ _)

/-- For any pivot, either its full part is inexpensive per vertex, or
isolating it costs little or can be charged to the paths it witnesses. -/
private lemma choose_block {S : Finset V} {v : V} (hv : v ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2 * Fintype.card V ≤ b * a^2) :
    ∃ P ⊆ S, v ∈ P ∧
      ((blockCost G S P).card : ℝ) ≤ 2*a*P.card + b*score G v := by
  have hc : ((blockCost G S {v}).card : ℝ) ≤ 2 * ((part G S v).card : ℝ) := by
    exact_mod_cast isolate_cost G S v
  have hb' := mul_nonneg hb (score_nonneg G v)
  rcases le_total ((part G S v).card : ℝ) a with hl | hl
  · refine ⟨{v},singleton_subset_iff.mpr hv,mem_singleton_self _,?_⟩
    rw [card_singleton,Nat.cast_one]
    linarith
  rcases le_total (score G v) (a^2) with hs | hs
  · refine ⟨part G S v,filter_subset _ _,mem_filter.mpr ⟨hv,fun h => h.ne rfl⟩,?_⟩
    have := mul_le_mul_of_nonneg_left hl ha.le
    linarith only [this, sq_nonneg a, hs, hb', pivot_cost G S v]
  · refine ⟨{v},singleton_subset_iff.mpr hv,mem_singleton_self _,?_⟩
    rw [card_singleton,Nat.cast_one]
    have hn : ((part G S v).card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
    linarith only [ha,hc,hn,hab,mul_le_mul_of_nonneg_left hs hb]

private def errors (S : Finset V) (c : V → V) : Finset (V × V) :=
  (S ×ˢ S) ∩ differences G.Adj (fun x y => c x ≠ c y)

private lemma extend {S P : Finset V} {v : V} (hv : v ∈ P)
    {c : V → V} (hc : ∀ x ∈ S \ P, c x ∈ S \ P) :
    errors G S (fun x => if x ∈ P then v else c x) ⊆ errors G (S \ P) c ∪ blockCost G S P := by
  rintro ⟨x,y⟩ h
  obtain ⟨hxy,h⟩ := mem_inter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hd := mem_differences.mp h
  by_cases h₁ : x ∈ P
  · refine mem_union_right _ (mem_filter.mpr ⟨hxy,?_⟩)
    by_cases h₂ : y ∈ P
    · simp only [ite_eq_left h₁,ite_eq_left h₂,ne_eq,not_true_eq_false,iff_false,not_not] at hd
      exact .inl ⟨h₁,h₂,hd⟩
    · have hne : v ≠ c y := fun he => (mem_sdiff.mp (hc y (mem_sdiff.mpr ⟨hy,h₂⟩))).2 (he ▸ hv)
      simp only [ite_eq_left h₁,ite_eq_right h₂,ne_eq,hne,not_false_eq_true,iff_true] at hd
      exact .inr (.inl ⟨h₁,h₂,hd⟩)
  · by_cases h₂ : y ∈ P
    · have hne : c x ≠ v := fun he => (mem_sdiff.mp (hc x (mem_sdiff.mpr ⟨hx,h₁⟩))).2 (he.symm ▸ hv)
      simp only [ite_eq_right h₁,ite_eq_left h₂,ne_eq,hne,not_false_eq_true,iff_true] at hd
      exact mem_union_right _ (mem_filter.mpr ⟨hxy,.inr (.inr ⟨h₁,h₂,hd⟩)⟩)
    · simp only [ite_eq_right h₁,ite_eq_right h₂] at hd
      exact mem_union_left _ (mem_inter.mpr ⟨mem_product.mpr
        ⟨mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩⟩,mem_differences.mpr hd⟩)

private theorem build (S : Finset V) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : 2 * Fintype.card V ≤ b * a^2) :
    ∃ c : V → V, (∀ x ∈ S, c x ∈ S) ∧
      ((errors G S c).card : ℝ) ≤ 2*a*S.card + b*∑ v ∈ S, score G v := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨id,by simp [errors]⟩
    obtain ⟨P,hP,hvP,hcost⟩ := choose_block G hv ha hb hab
    obtain ⟨c,hc,he⟩ := ih (S \ P) (sdiff_ssubset hP ⟨v,hvP⟩)
    refine ⟨fun x => if x ∈ P then v else c x,?_,?_⟩
    · intro x hx
      change (if x ∈ P then v else c x) ∈ S
      split
      · exact hv
      · exact (mem_sdiff.mp (hc x (mem_sdiff.mpr ⟨hx,by assumption⟩))).1
    have hc' := (card_le_card (extend G hvP hc)).trans (card_union_le _ _)
    refine (Nat.cast_le.mpr hc').trans ?_
    rw [Nat.cast_add]
    refine (add_le_add he hcost).trans ?_
    have hcard : ((S \ P).card : ℝ) + P.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hP
    have hsum : score G v ≤ ∑ x ∈ P, score G x :=
      single_le_sum (fun x _ => score_nonneg G x) hvP
    rw [← hcard, ← sum_sdiff hP (f := score G)]
    linarith only [mul_le_mul_of_nonneg_left hsum hb]

end PathRemoval
open PathRemoval

/-- Editing ordered pairs to a complete multipartite graph. The threshold
can be taken to be the cube of the error tolerance divided by 192. -/
theorem path_removal (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V), ((badPaths G).card : ℝ) ≤ δ * (Fintype.card V : ℝ)^3 →
      ∃ c : V → V, (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε * (Fintype.card V : ℝ)^2 := by
  refine ⟨ε^3/192, by positivity, ?_⟩
  intro V _ _ _ G h
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  let a := ε*n/4
  let b := 2*n/a^2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : 2 * n ≤ b * a^2 := by unfold b; rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨c,_,hc⟩ := build G univ ha hb hab
  rw [score_total,card_univ] at hc
  unfold errors at hc
  rw [univ_product_univ,univ_inter] at hc
  refine ⟨c,hc.trans ?_⟩
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)) hb)).trans_eq ?_
  change 2*a*n + b * (3*(ε^3/192*n^3)) = ε*n^2
  unfold b a
  field_simp
  ring

end
end KiwiLean.P6a
