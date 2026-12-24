import KiwiLean.R011CapUnary
import KiwiLean.R011CapArithmetic

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I : Finset α} {A : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ}

namespace Cap

private theorem inj (chart : Chart s A I w b) (ha : OnGround s A) :
    Set.InjOn (fun a : Finset α => a ∩ I) ↑A := by
  intro a ha' d hd e
  change a ∩ I = d ∩ I at e
  ext i
  by_cases hi : i ∈ s
  · have eq : bit a i = bit d i := by
      rw [chart.repr a ha' i hi,chart.repr d hd i hi,e]
    by_cases ia : i ∈ a <;> by_cases id : i ∈ d <;> simp [bit,ia,id] at eq ⊢
  · exact iff_of_false (fun h => hi (ha a ha' h)) (fun h => hi (ha d hd h))

/-- With six or more patterns, strict majority forces every pattern
containing each pivot to occur. Seven nonempty patterns would be needed. -/
theorem three (chart : Chart s A I w b) (ha : OnGround s A) (ma : Maj s A)
    (h : I.card = 3) (upper : A.card ≤ 6) : A.card ≤ 5 := by
  by_contra! lower
  have all : I.powerset.erase ∅ ⊆ proj A I := by
    intro p hp
    obtain ⟨pn,pm⟩ := mem_erase.mp hp
    have pi := mem_powerset.mp pm
    obtain ⟨i,ip⟩ := nonempty_iff_ne_empty.mpr pn
    have hi := pi ip
    let L := A.filter (fun a => i ∈ a)
    let g (a : Finset α) := (a ∩ I).erase i
    have gi : Set.InjOn g ↑L := by
      intro a ha' d hd eq
      obtain ⟨ha',ia⟩ := mem_filter.mp ha'
      obtain ⟨hd,id⟩ := mem_filter.mp hd
      apply inj chart ha ha' hd
      exact (insert_erase (mem_inter.mpr ⟨ia,hi⟩)).symm.trans
        ((congrArg (insert i) eq).trans (insert_erase (mem_inter.mpr ⟨id,hi⟩)))
    have sub : L.image g ⊆ (I.erase i).powerset := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr (erase_subset_erase _ inter_subset_right)
    have maj : A.card < 2 * L.card := ma _ (chart.sub hi)
    have eq : L.image g = (I.erase i).powerset := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injOn gi,card_powerset,card_erase_of_mem hi,h]
      omega
    have pe : p.erase i ∈ L.image g := eq.symm ▸ mem_powerset.mpr (erase_subset_erase _ pi)
    obtain ⟨a,ha',e⟩ := mem_image.mp pe
    obtain ⟨ha',ia⟩ := mem_filter.mp ha'
    refine mem_image.mpr ⟨a,ha',?_⟩
    exact (insert_erase (mem_inter.mpr ⟨ia,hi⟩)).symm.trans
      ((congrArg (insert i) e).trans (insert_erase ip))
  have hcard := (card_le_card all).trans (show (proj A I).card ≤ A.card from card_image_le)
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,h] at hcard
  omega

private theorem extend (chart : Chart s A I w b) (ma : Maj s A)
    (mixed : ∀ i ∈ I, ∃ j ∈ s, w j i < 0) {T : Finset α}
    (stop : ∀ j ∈ s, (fresh I T (w j)).card ≤ 1)
    (base : ((proj A T).card : ℚ) / 2 ^ T.card ≤ bound T.card)
    (U : Finset α) (ui : U ⊆ I) (tu : T ⊆ U) :
    ((proj A U).card : ℚ) / 2 ^ U.card ≤ bound U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ut : U ⊆ T
    · rwa [Subset.antisymm ut tu]
    obtain ⟨i,iu,it⟩ := not_subset.mp ut
    have te : T ⊆ U.erase i := fun x hx => mem_erase.mpr ⟨fun e => it (e ▸ hx),tu hx⟩
    have ei := (erase_subset i U).trans ui
    obtain ⟨j,hj,neg⟩ := mixed _ (ui iu)
    have stop' : (fresh I (U.erase i) (w j)).card ≤ 1 := by
      apply le_trans _ (stop j hj)
      apply card_le_card
      intro x hx
      obtain ⟨xi,xe,nz⟩ := mem_fresh.mp hx
      exact mem_fresh.mpr ⟨xi,fun h => xe (te h),nz⟩
    have prev := ih _ (erase_ssubset iu) ei te
    have step := unary chart ma stop' ei (ui iu) (notMem_erase i U) hj neg
    rw [insert_erase iu] at step
    apply step.trans
    have finish := unary_le_bound (U.erase i).card
    rw [card_erase_add_one iu] at finish
    exact (add_le_add_left (div_le_div_of_nonneg_right prev (by norm_num : (0:ℚ) ≤ 2)) _).trans finish

theorem initial_bound (chart : Chart s A I w b) (ha : OnGround s A) (ma : Maj s A)
    (hn : 2 ≤ I.card) (mixed : ∀ i ∈ I, ∃ j ∈ s, w j i < 0) :
    (A.card : ℚ) / 2^I.card ≤ bound I.card := by
  have sub (p) (hp : p ∈ proj A I) : p ⊆ I := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact inter_subset_right
  have pass (j : ↥s) (p) (hp : p ∈ proj A I) :
      b j + (∑ i ∈ p, w j i) = 0 ∨ b j + (∑ i ∈ p, w j i) = 1 := by
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hp
    rw [← chart.repr _ ha' j j.property]
    unfold bit
    split <;> simp
  obtain ⟨T,ti,l,tl,tr,st⟩ := exists_greedy_trace (proj A I) I
    (fun j : ↥s => w j) (fun j => b j) sub pass
  have stop (j) (hj : j ∈ s) : (fresh I T (w j)).card ≤ 1 := st ⟨j,hj⟩
  have nz : 0 < T.card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    obtain ⟨j,hj,neg⟩ := mixed i hi
    by_cases it : i ∈ T
    · exact card_pos.mpr ⟨i,it⟩
    obtain ⟨x,hx,_⟩ := (row chart ma (stop j hj) ti hi it hj neg).2
    exact card_pos.mpr ⟨x,hx⟩
  have eq : (proj A I).image (fun a => a ∩ T) = proj A T := by
    simp only [proj,image_image,Function.comp_def,inter_assoc,inter_eq_right.mpr ti]
  have base := trace_bound tr (tl ▸ nz)
  rw [eq,← tl] at base
  have finish := extend chart ma mixed stop base I Subset.rfl ti
  rw [proj,card_image_of_injOn (inj chart ha)] at finish
  exact finish

end Cap

/-- Dimension-density cap (1) for a strict-majority chart with a negative
coefficient in each pivot column. -/
theorem chart_cap (chart : Chart s A I w b) (ha : OnGround s A) (ma : Maj s A)
    (hn : 2 ≤ I.card) (mixed : ∀ i ∈ I, ∃ j ∈ s, w j i < 0) :
    (A.card : ℚ) / 2^I.card ≤ H I.card := by
  have h := Cap.initial_bound chart ha ma hn mixed
  by_cases small : I.card ≤ 3
  · rw [Cap.bound,ite_eq_left small] at h
    rcases (show I.card = 2 ∨ I.card = 3 by omega) with e | e
    · simpa [e,H] using h
    · rw [e] at h ⊢
      have up : A.card ≤ 6 := by exact_mod_cast (show (A.card : ℚ) ≤ 6 by linarith)
      have le : (A.card : ℚ) ≤ 5 := by exact_mod_cast Cap.three chart ha ma e up
      norm_num [H]
      linarith
  simpa [Cap.bound,small] using h

#print axioms chart_cap

end KiwiLean.R011
