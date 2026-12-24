import KiwiLean.R404.ShortcutGraphSplice

/-! R404 SHORTCUTS §3: after a replacement and loop erasure, the
surviving ordered vertices map back nondecreasingly to the old
vertices and move by at most the shortcut radius. -/

noncomputable section

open Set Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404

def OrderedListWithin {X : Type*} [PseudoMetricSpace X] [Inhabited X] (new old : List X) (η : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < new.length, f i < old.length) ∧
    (∀ i j, i ≤ j → j < new.length → f i ≤ f j) ∧
    ∀ i < new.length, dist (shortcutListPoint new i) (shortcutListPoint old (f i)) ≤ η

theorem OrderedListWithin.refl {X : Type*} [PseudoMetricSpace X] [Inhabited X] (p : List X) :
    OrderedListWithin p p 0 :=
  ⟨id,(fun _ h => h),(fun _ _ h _ => h),fun _ _ => le_of_eq (dist_self _)⟩

theorem OrderedListWithin.mono {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    {A B : List X} {η η' : ℝ} (h : OrderedListWithin A B η) (hη : η ≤ η') :
    OrderedListWithin A B η' := by
  obtain ⟨f,h₁,h₂,h₃⟩ := h
  exact ⟨f,h₁,h₂,fun i hi => (h₃ i hi).trans hη⟩

theorem OrderedListWithin.trans {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    {A B C : List X} {η η' : ℝ} (h : OrderedListWithin A B η) (h' : OrderedListWithin B C η') :
    OrderedListWithin A C (η+η') := by
  obtain ⟨f,h₁,h₂,h₃⟩ := h
  obtain ⟨g,g₁,g₂,g₃⟩ := h'
  exact ⟨g ∘ f,fun i hi => g₁ _ (h₁ i hi),fun i j hij hj => g₂ _ _ (h₂ i j hij hj) (h₁ j hj),
    fun i hi => (dist_triangle _ (shortcutListPoint B (f i)) _).trans (add_le_add (h₃ i hi) (g₃ _ (h₁ i hi)))⟩

theorem orderedListWithin_of_sublist {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    {old new : List X} (h : new <+ old) : OrderedListWithin new old 0 := by
  obtain ⟨f,h₁,h₂,h₃⟩ := ordered_index_map_of_sublist h
  refine ⟨f,h₁,?_,fun i hi => by rw [h₃ i hi,dist_self]⟩
  intro i j hij hj
  rcases hij.eq_or_lt with rfl|hij
  · exact le_rfl
  · exact (h₂ i j hij hj).le

theorem orderedListWithin_of_splice {X : Type*} [PseudoMetricSpace X] [Inhabited X]
    (front mid replacement back : List X) {η : ℝ} (hη : 0 ≤ η) (hMid : 0 < mid.length)
    (hNear : ∀ z ∈ replacement, dist z (shortcutListPoint mid 0) ≤ η) :
    OrderedListWithin (front++(replacement++back)) (front++(mid++back)) η := by
  let L := front.length
  let S := replacement.length
  let M := mid.length
  let R := back.length
  let old := front++(mid++back)
  let new := front++(replacement++back)
  let f (i : ℕ) := if i < L then i else if i < L+S then L else L+M+(i-(L+S))
  have hOld : old.length = L+M+R := by simp only [old,List.length_append,add_assoc,L,M,R]
  have hNew : new.length = L+S+R := by simp only [new,List.length_append,add_assoc,L,S,R]
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    change i < new.length at hi
    rw [hNew] at hi
    change f i < old.length
    rw [hOld]
    have hM : 0 < M := hMid
    unfold f
    split_ifs <;> omega
  · intro i j hij _
    by_cases h₁ : i < L <;> by_cases h₂ : j < L <;>
      by_cases h₃ : i < L+S <;> by_cases h₄ : j < L+S <;>
      simp only [f,h₁,h₂,h₃,h₄,ite_true,ite_false] <;> omega
  · intro i hi
    change i < new.length at hi
    rw [hNew] at hi
    change dist (shortcutListPoint new i) (shortcutListPoint old (f i)) ≤ η
    by_cases hL : i < L
    · have hF : f i = i := by simp [f,hL]
      rw [hF,show shortcutListPoint new i = shortcutListPoint front i from shortcutListPoint_append_left front _ hL,
        show shortcutListPoint old i = shortcutListPoint front i from shortcutListPoint_append_left front _ hL,dist_self]
      exact hη
    · by_cases hS : i < L+S
      · have hF : f i = L := by simp [f,hL,hS]
        have hI : i-L < replacement.length := by change i-L < S; omega
        have hPoint : shortcutListPoint replacement (i-L) ∈ replacement := by
          unfold shortcutListPoint
          rw [List.getElem?_eq_getElem hI,Option.getD_some]
          exact List.getElem_mem hI
        have hNewI : shortcutListPoint new i = shortcutListPoint replacement (i-L) := by
          generalize he : i-L = k
          have hi' : i = L+k := by omega
          rw [hi']
          exact (shortcutListPoint_append_right front _ k).trans (shortcutListPoint_append_left replacement _ (he ▸ hI))
        have hOldL : shortcutListPoint old L = shortcutListPoint mid 0 := by
          simpa only [add_zero] using (shortcutListPoint_append_right front (mid++back) 0).trans
            (shortcutListPoint_append_left mid back hMid)
        rw [hF,hOldL,hNewI]
        exact hNear _ hPoint
      · have hi' : i = L+(S+(i-(L+S))) := by omega
        let j := i-(L+S)
        have hF : f i = L+(M+j) := by simp [f,hL,hS,j,add_assoc]
        have hP₁ : shortcutListPoint new i = shortcutListPoint back j := by
          rw [show i = L+(S+j) from hi']
          exact (shortcutListPoint_append_right front _ _).trans (shortcutListPoint_append_right replacement _ j)
        have hP₂ : shortcutListPoint old (f i) = shortcutListPoint back j := by
          rw [hF]
          exact (shortcutListPoint_append_right front _ _).trans (shortcutListPoint_append_right mid _ j)
        rw [hP₁,hP₂,dist_self]
        exact hη

theorem orderedListWithin_walkBypass_of_splice {V X : Type*} [PseudoMetricSpace X] [Inhabited X]
    [DecidableEq V] {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (embed : V → X)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ p.length)
    (q : G.Walk (p.getVert k) (p.getVert l)) {η : ℝ} (hη : 0 ≤ η)
    (hNear : ∀ z ∈ q.support, dist (embed z) (embed (p.getVert k)) ≤ η) :
    OrderedListWithin ((p.shortcutSplice k l q).bypass.support.map embed) (p.support.map embed) η := by
  let front := (p.support.take k).map embed
  let mid := (p.shortcutOldMiddle k l).map embed
  let replacement := q.support.dropLast.map embed
  let back := (p.support.drop l).map embed
  have hOld : p.support.map embed = front ++ (mid ++ back) := by
    conv_lhs => rw [p.shortcut_support_decompose hkl.le]
    simp only [List.map_append,front,mid,back]
  have hNew : (p.shortcutSplice k l q).support.map embed = front ++ (replacement ++ back) := by
    rw [p.shortcutSplice_support (hkl.le.trans hl) hl]
    simp only [List.map_append,front,replacement,back]
  have hM : 0 < mid.length := by
    simpa only [mid,List.length_map,p.shortcutOldMiddle_length hl] using (Nat.sub_pos_of_lt hkl)
  have hNear' : ∀ z ∈ replacement, dist z (shortcutListPoint mid 0) ≤ η := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have H := p.shortcutListPoint_map_oldMiddle embed hl (Nat.sub_pos_of_lt hkl)
    rw [add_zero] at H
    exact (by rw [show shortcutListPoint mid 0 = embed (p.getVert k) from H]
              exact hNear _ (List.dropLast_subset _ hu))
  have hSub := orderedListWithin_of_sublist (((p.shortcutSplice k l q).support_bypass_sublist_support).map embed)
  rw [hOld]
  rw [hNew] at hSub
  simpa only [zero_add] using hSub.trans (orderedListWithin_of_splice front mid replacement back hη hM hNear')

#print axioms orderedListWithin_of_splice
#print axioms orderedListWithin_walkBypass_of_splice

end KiwiLean.R404
