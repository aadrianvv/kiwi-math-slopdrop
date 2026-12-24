import KiwiLean.P6b.ExactMaximumScale
import KiwiLean.P6b.ExactMaximumRecipe
import KiwiLean.P6b.ExactFanWitness

/-! The exact eventual maximum, comparing all numerical candidates and
retaining all maximizing shape ties. -/
namespace KiwiLean.P6b.Exact

open KiwiLean.P6a Filter Finset
open scoped Classical
noncomputable section

variable {p x : ℝ} {k n : ℕ}

theorem maximum_score_attained (h : x ∈ maximumScores k p n) :
    ∃ l, Realizes n (targetEdges p n) l ∧ (l:ℝ) = x := by
  obtain ⟨m,hm,hn,h⟩ := h
  rcases h with ⟨i,h,hi,he,rfl⟩ | ⟨a,b,d,hab,hs,_,hd,ht,he,rfl⟩
  · exact internal_maximum_attained hm hn he hi
  · exact feasible_fan m hab hs hd ht hn he

theorem maximum_scores_bound (h : x ∈ maximumScores k p n) :
    x ≤ fPlus n (1-p) := upper_from_exact_score _ (fun _ hx ↦ maximum_score_attained hx) h

private theorem sizes_reindex {V : Type} [Fintype V] (r : Fin k ≃ Fin k) (c : V → Fin k) (i : Fin k) :
    sizes (r ∘ c) i = sizes c (r.symm i) := by
  unfold sizes
  congr 1
  ext x
  simp only [colorPart,mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor
  · intro hx
    rw [← hx,r.symm_apply_apply]
  · intro hx
    rw [hx,r.apply_symm_apply]

private theorem cross_reindex {V : Type} [Fintype V] (r : Fin k ≃ Fin k) (c : V → Fin k) :
    crossCount (sizes (r ∘ c)) = crossCount (sizes c) := by
  have hh : sizes (r ∘ c) = fun i ↦ sizes c (r.symm i) := funext (sizes_reindex r c)
  rw [hh,crossCount,crossCount]
  rw [Equiv.sum_comp r.symm (sizes c),Equiv.sum_comp r.symm (fun i ↦ (sizes c i)^2)]

theorem maximum_recipe_of_fits {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    [Nonempty V] {α C : ℝ} {K : ℕ} {c : V → Fin k}
    (ha : 0 < α) (hk : 2 ≤ k) (hC : C < Fintype.card V)
    (hc : comparisons V = targetEdges p (Fintype.card V))
    (hopt : fPlus (Fintype.card V) (1-p) ≤ extensions V)
    (h : Fits p (compGraph V) c α K (wordTolerance α k))
    (hb : ∀ {m : Fin k → ℕ} (e : Blocks m ≃ V)
      (_hs : ∀ x y, e x < e y → x.1 < y.1),
      let n := Fintype.card V
      let d := (omissions e).card
      (∀ i, (n:ℝ)/sizeRecip α ≤ (m i-2*d+1 : ℕ)) →
      2*(d:ℝ)*k*sizeRecip α/n ≤ 1/2 →
      ∑ w ∈ usableNonstar e, wordMass e w ≤
        C*((orderedPairs (omissions e)).card:ℝ)/(n:ℝ)^4) :
    MaximumRecipe (V := V) k p (extensions V:ℝ) := by
  classical
  refine ⟨hc,?_⟩
  by_cases hd : missingCount (compGraph V) c = 0
  · obtain ⟨hj,hs,⟨i,hi⟩,hv⟩ := internal_maximum_of_fits hopt h hd
    have hh := cross_balance (compGraph V) c
    rw [h.edges,hd,add_zero] at hh
    exact .inl ⟨c,i,_,fun i ↦ Nat.zero_lt_of_lt (h.roomy i),hj,hs,rfl,hi,hh.symm,hv⟩
  · have hi := (Nat.mul_eq_zero.mp h.loc.2.2.2).resolve_right hd
    have hroom (i : Fin k) : 2*missingCount (compGraph V) c < sizes c i := by
      have hh := h.roomy i
      omega
    obtain ⟨r,e,_,hs,he,ho⟩ := ordered_slots c (Fintype.card_fin k) hi hroom
    let m := sizes (r ∘ c)
    let d := (omissions e).card
    let n := Fintype.card V
    have hd' : 1 ≤ d := Nat.pos_of_ne_zero (fun hh ↦ hd (he.symm.trans hh))
    have hm (i : Fin k) : 2*d < m i := by
      simpa only [m,sizes_reindex,he,d] using hroom (r.symm i)
    obtain ⟨a,b,hab,hsab,hpair⟩ := least_pair_exists (m := m) (by rwa [Fintype.card_fin])
    have ht : d ≤ m b := by have H := hm b; omega
    have hsum : ∑ i, m i = n := color_total (r ∘ c)
    have hsn (i : Fin k) : m i ≤ n := by
      rw [← hsum]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hC' : crossCount m = targetEdges p n + d := by
      change crossCount (sizes (r ∘ c)) = targetEdges p n+d
      rw [cross_reindex]
      have hh := h.deficit
      have hh' : d = crossCount (sizes c)-targetEdges p n := he.trans hh
      omega
    obtain ⟨_,hM,hsmall⟩ := h.word_scales ha (Fintype.card_pos_iff.mpr inferInstance)
    have hM' (i : Fin k) : (n:ℝ)/sizeRecip α ≤ (m i-2*d+1 : ℕ) := by
      simpa only [m,sizes_reindex,n,d,he] using hM (r.symm i)
    have hz := hb e hs hM' (by simpa only [d,he] using hsmall)
    have hU := upper_missing_at_list e hs ho hd' ht hsab hpair (hsn a) (hsn b) hC hz
    obtain ⟨l,hl,hl'⟩ := feasible_fan m hab hsab hd' ht hsum hC'
    have hle : l ≤ fPlus n (1-p) :=
      le_csSup (bounded_extensions _ _) ⟨_,hl,targetEdges_lower _ _⟩
    have hden : 0 < (((∏ i, (m i).factorial):ℕ):ℝ) := by push_cast; positivity
    have hc' : (extensions V:ℝ) ≤ layerBase m * (1+starGain (m a) (m b) d) := by
      have H := (div_le_iff₀ hden).mp hU.1
      simpa only [layerBase,Nat.cast_prod,mul_comm] using H
    have heq : (extensions V:ℝ) = layerBase m * (1+starGain (m a) (m b) d) :=
      hc'.antisymm (hl'.symm.trans_le (Nat.cast_le.mpr (hle.trans hopt)))
    have hh : (extensions V:ℝ)/(∏ i,(m i).factorial : ℕ) =
        1+starGain (m a) (m b) d := by
      apply (div_eq_iff hden.ne').mpr
      simpa only [layerBase,Nat.cast_prod,mul_comm] using heq
    exact .inr ⟨m,e,a,b,d,fun i ↦ Nat.zero_lt_of_lt (hm i),hab,hsab,hpair,hd',ht,
      rfl,hs,ho,hU.2.mp hh,hC',heq⟩

theorem maximum_theorem (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop,
      IsGreatest (maximumScores ⌈1/p⌉₊ p n) (fPlus n (1-p):ℝ) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V], Fintype.card V = n →
        (((1-p)*(n.choose 2:ℝ) ≤ comparisons V ∧ extensions V = fPlus n (1-p)) ↔
          ∃ x, MaximumRecipe (V := V) ⌈1/p⌉₊ p x ∧ IsGreatest (maximumScores ⌈1/p⌉₊ p n) x) := by
  have hu : p < 1 := by linarith only [hp']
  have hk : 2 ≤ ⌈1/p⌉₊ := by
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_one,lt_div_iff₀ hp,one_mul]; exact hu))
  obtain ⟨α,ha,K,hloc⟩ := poset_localizes hp hp'
  have hr : 0 < sizeRecip α := by unfold sizeRecip; positivity
  obtain ⟨C,_,hb⟩ := nonstar_remainder ⌈1/p⌉₊ hr
  have hC : ∀ᶠ n : ℕ in atTop, C < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)
  filter_upwards [hloc _ (wordTolerance_pos ha _),exact_attainment hp hu,eventually_gt_atTop (0:ℕ),hC]
    with n hs hat hn hC'
  have necessity (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W]
      (hw : Fintype.card W = n) (hc : comparisons W = targetEdges p n)
      (hv : extensions W = fPlus n (1-p)) : MaximumRecipe (V := W) ⌈1/p⌉₊ p (extensions W:ℝ) := by
    subst n
    let : Nonempty W := Fintype.card_pos_iff.mp hn
    obtain ⟨c,hc'⟩ := (hs W rfl).1 hc hv.ge
    exact maximum_recipe_of_fits ha hk hC' hc hv.ge hc' (fun e he ↦ hb e he hn)
  have hgreat : IsGreatest (maximumScores ⌈1/p⌉₊ p n) (fPlus n (1-p):ℝ) := by
    obtain ⟨W,_,_,_,hw,hc,hv⟩ := hat.1
    have hh := (necessity W hw hc hv).correct.2.2
    rw [hw,hv] at hh
    exact ⟨hh,fun _ h ↦ maximum_scores_bound h⟩
  refine ⟨hgreat,?_⟩
  intro V fv dv pv hv
  constructor
  · rintro ⟨hc,he⟩
    have hrV : Realizes n (comparisons V) (extensions V) := ⟨V,fv,dv,pv,hv,rfl,rfl⟩
    have hcount := (plus_saturates hrV hc he.ge).1
    exact ⟨_,necessity V hv hcount he,by rwa [he]⟩
  · rintro ⟨x,h,hx⟩
    obtain ⟨hc,he,_⟩ := h.correct
    rw [hv] at hc
    exact ⟨hc.symm ▸ targetEdges_lower _ _,Nat.cast_injective (he.trans (hx.unique hgreat))⟩

#print axioms maximum_score_attained
#print axioms maximum_recipe_of_fits
#print axioms maximum_theorem

end
end KiwiLean.P6b.Exact
