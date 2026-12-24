import KiwiLean.P6b.ExactInternalModels
import KiwiLean.P6b.ExactMinimumValues

/-! Every admissible internal star is feasible, for either objective,
including h=0. Only its designated part needs at least h+1 points. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Nonempty V]

private theorem dual_comparisons (P Q : PartialOrder V)
    (hg : @compGraph V P = (@compGraph V Q)ᶜ) :
    @comparisons V _ P + @comparisons V _ Q = (Fintype.card V).choose 2 := by
  rw [← @compare_edges V _ P _,graph_count_eq hg]
  exact @incomparability_edges V _ Q _

variable [DecidableEq V] [Fintype I] [LinearOrder I] [Nonempty I]

theorem internal_candidates (c : V → I) (hs : ∀ i, 0 < sizes c i)
    {i : I} {h : ℕ} (hi : h+1 ≤ sizes c i) :
    (∃ u, Realizes (Fintype.card V) (crossCount (sizes c)+h) u ∧
      u*(h+1) = ∏ a, (sizes c a).factorial) ∧
    (∃ l, Realizes (Fintype.card V) ((Fintype.card V).choose 2-(crossCount (sizes c)+h)) l ∧
      l*(∏ a, (sizes c a).factorial) = (h+1)*(Fintype.card V).factorial) := by
  have hm (x : V) : x ∈ colorPart c i ↔ c x = i := by simp [colorPart]
  obtain ⟨z,hz⟩ := card_pos.mp (hs i)
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq
    (show h ≤ ((colorPart c i).erase z).card by
      rw [card_erase_of_mem hz]
      unfold sizes at hi
      omega)
  let r (a : I) := (Fintype.equivFin I a).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin I).injective
  obtain ⟨P,Q,hg,hd,hi',hj,hup,hlo⟩ := internal_models c r hr z T
    (fun h ↦ (mem_erase.mp (ht h)).1 rfl)
    (fun x hx ↦ ((hm x).mp (mem_erase.mp (ht hx)).2).trans ((hm z).mp hz).symm)
  rw [htc] at hi'
  have hu : @comparisons V _ P = crossCount (sizes c)+h := by
    let _ := P
    have hc := cross_balance (compGraph V) c
    rw [hd,add_zero,hi',compare_edges] at hc
    exact hc
  have hl : @comparisons V _ Q = (Fintype.card V).choose 2-(crossCount (sizes c)+h) := by
    have he := dual_comparisons P Q hg
    omega
  constructor
  · let _ := P
    refine ⟨extensions V,⟨V,inferInstance,inferInstance,P,rfl,hu,rfl⟩,?_⟩
    have he := (joined_upper c hs hj).2.mpr hup
    rwa [hi'] at he
  · let _ := Q
    refine ⟨extensions V,⟨V,inferInstance,inferInstance,Q,rfl,hl,rfl⟩,?_⟩
    rw [hg] at hd hi'
    have he := (parallel_lower c hs hd).2.mpr hlo
    rwa [hi'] at he

variable {k n h : ℕ} {p : ℝ} {m : Fin k → ℕ} {i : Fin k}

private theorem size_candidates (hm : ∀ a, 0 < m a) (hn : ∑ a, m a = n)
    (he : crossCount m + h = targetEdges p n) (hi : h+1 ≤ m i) :
    (∃ u, Realizes n (targetEdges p n) u ∧ u*(h+1) = ∏ a, (m a).factorial) ∧
    (∃ l, Realizes n (n.choose 2 - targetEdges p n) l ∧
      l*(∏ a, (m a).factorial) = (h+1)*n.factorial) := by
  have hb : Fintype.card (Blocks m) = n := by
    simp only [Blocks,Fintype.card_sigma,Fintype.card_fin,hn]
  let e : Blocks m ≃ Fin n := Fintype.equivFinOfCardEq hb
  let c := paint e
  have hs : sizes c = m := by
    funext a
    have hh : colorPart c a = letter (paint e) a := by
      ext x
      simp only [colorPart,mem_filter,mem_univ,true_and,mem_letter,c]
    rw [sizes,hh]
    exact mem_words.mp (paint_mem e) a
  let _ : Nonempty (Fin k) := ⟨i⟩
  let _ : Nonempty (Fin n) := ⟨e ⟨i,⟨0,hm i⟩⟩⟩
  have H := internal_candidates c (by rwa [hs]) (i := i) (h := h) (by rwa [hs])
  rwa [Fintype.card_fin,hs,he] at H

theorem internal_maximum_attained (hm : ∀ a, 0 < m a) (hn : ∑ a, m a = n)
    (he : crossCount m + h = targetEdges p n) (hi : h+1 ≤ m i) :
    ∃ l, Realizes n (targetEdges p n) l ∧ (l:ℝ) = (∏ i, ((m i).factorial:ℝ))/((h:ℝ)+1) := by
  obtain ⟨l,hr,hv⟩ := (size_candidates hm hn he hi).1
  refine ⟨l,hr,(eq_div_iff (by positivity)).mpr ?_⟩
  exact_mod_cast hv

theorem internal_minimum_attained (hm : ∀ a, 0 < m a) (hn : ∑ a, m a = n)
    (he : crossCount m + h = targetEdges p n) (hi : h+1 ≤ m i) :
    ∃ l, Realizes n (n.choose 2 - targetEdges p n) l ∧
      (l:ℝ) = ((h:ℝ)+1) * chainBase m n := by
  obtain ⟨l,hr,hv⟩ := (size_candidates hm hn he hi).2
  have hF : 0 < ∏ a, ((m a).factorial:ℝ) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨l,hr,?_⟩
  rw [chainBase,← mul_div_assoc,eq_div_iff hF.ne']
  exact_mod_cast hv

#print axioms internal_candidates
#print axioms internal_maximum_attained
#print axioms internal_minimum_attained
end
end KiwiLean.P6b.Exact
