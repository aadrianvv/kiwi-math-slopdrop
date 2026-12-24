import KiwiLean.R404.ShortcutListSurgery

/-! R404 SHORTCUTS §3: exact support identities for splicing a
literal graph walk, retaining the prefix before k and the suffix
at l. The removed and inserted blocks are aligned as lists. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical List

open KiwiLean.R404

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {x y : V}

def shortcutSplice (p : G.Walk x y) (k l : ℕ) (q : G.Walk (p.getVert k) (p.getVert l)) :
    G.Walk x y := (p.take k).append (q.append (p.drop l))

def shortcutOldMiddle (p : G.Walk x y) (k l : ℕ) : List V :=
  (p.support.drop k).take (l-k)

theorem shortcutOldMiddle_length (p : G.Walk x y) {k l : ℕ} (hl : l ≤ p.length) :
    (p.shortcutOldMiddle k l).length = l-k := by
  rw [shortcutOldMiddle,List.length_take,List.length_drop,p.length_support,min_eq_left]
  omega

theorem shortcut_support_decompose (p : G.Walk x y) {k l : ℕ} (hkl : k ≤ l) :
    p.support = p.support.take k ++ (p.shortcutOldMiddle k l ++ p.support.drop l) := by
  have he : p.support.drop l = (p.support.drop k).drop (l-k) := by
    rw [List.drop_drop,show k+(l-k)=l by omega]
  rw [shortcutOldMiddle,he,List.take_append_drop,List.take_append_drop]

theorem shortcutSplice_support (p : G.Walk x y) {k l : ℕ} (hk : k ≤ p.length) (hl : l ≤ p.length)
    (q : G.Walk (p.getVert k) (p.getVert l)) :
    (p.shortcutSplice k l q).support = p.support.take k ++ (q.support.dropLast ++ p.support.drop l) := by
  have hFront : (p.take k).support.dropLast = p.support.take k := by
    rw [support_take,List.dropLast_eq_take,List.length_take,p.length_support,min_eq_left (by omega),
      show k+1-1 = k by omega,List.take_take,min_eq_left (by omega)]
  have hBack : (p.drop l).support = p.support.drop l := by
    rw [drop_support_eq_support_drop_min,min_eq_left hl]
  rw [shortcutSplice,support_append_eq_support_dropLast_append,support_append_eq_support_dropLast_append,hFront,hBack]

theorem shortcutListPoint_map_support {X : Type*} [Inhabited X] (p : G.Walk x y) (embed : V → X)
    {i : ℕ} (hi : i ≤ p.length) :
    shortcutListPoint (p.support.map embed) i = embed (p.getVert i) := by
  have h : i < p.support.length := by rw [p.length_support]; omega
  rw [p.getVert_eq_support_getElem hi]
  unfold shortcutListPoint
  simp only [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]

theorem shortcutListPoint_map_oldMiddle {X : Type*} [Inhabited X] (p : G.Walk x y)
    (embed : V → X) {k l i : ℕ} (hl : l ≤ p.length) (hi : i < l-k) :
    shortcutListPoint ((p.shortcutOldMiddle k l).map embed) i = embed (p.getVert (k+i)) := by
  have hKL : k+i ≤ p.length := by omega
  rw [← p.shortcutListPoint_map_support embed hKL]
  unfold shortcutListPoint shortcutOldMiddle
  rw [List.getElem?_map,List.getElem?_take_of_lt hi,List.getElem?_drop,List.getElem?_map]

end SimpleGraph.Walk

namespace KiwiLean.R404

/-- State the exact size decrease for a real graph shortcut between
indexed vertices. The old interior block and the retained portions
are now constructed from the input path, rather than supplied as
identities describing an abstract surgery. -/
theorem shortcutGraphPackingCount_strict_of_splice {V X : Type*} [PseudoMetricSpace X] [Inhabited X]
    [DecidableEq V] {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (embed : V → X)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ p.length)
    (q : G.Walk (p.getVert k) (p.getVert l)) {a : ℝ} (ha : 0 < a)
    (hShort : ∀ u ∈ q.support, ∀ v ∈ q.support, dist (embed u) (embed v) < a)
    {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) (hjl : j < l)
    (hStep : ∀ k, i ≤ k → k < j → dist (embed (p.getVert k)) (embed (p.getVert (k+1))) ≤ a)
    (hFar : 12*a ≤ dist (embed (p.getVert i)) (embed (p.getVert j))) :
    shortcutListPackingCount ((p.shortcutSplice k l q).bypass.support.map embed) a <
      shortcutListPackingCount (p.support.map embed) a := by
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
  have hLen : mid.length = l-k := by simp only [mid,List.length_map,p.shortcutOldMiddle_length hl]
  have hOldMid {r : ℕ} (hr : r < l-k) :
      shortcutListPoint mid r = embed (p.getVert (k+r)) :=
    p.shortcutListPoint_map_oldMiddle embed hl hr
  have hLo : i-k ≤ j-k := Nat.sub_le_sub_right hij k
  have hHi : j-k < mid.length := by rw [hLen]; omega
  have hShort' (i j : ℕ) (hi : i < replacement.length) (hj : j < replacement.length) :
      dist (shortcutListPoint replacement i) (shortcutListPoint replacement j) < a := by
    unfold replacement at hi hj ⊢
    rw [List.length_map] at hi hj
    unfold shortcutListPoint
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
    exact hShort _ (List.dropLast_subset _ (List.getElem_mem hi)) _ (List.dropLast_subset _ (List.getElem_mem hj))
  have hStep' (r : ℕ) (hr : i-k ≤ r) (hr' : r < j-k) :
      dist (shortcutListPoint mid r) (shortcutListPoint mid (r+1)) ≤ a := by
    rw [hOldMid (by omega),hOldMid (by omega),← add_assoc]
    exact hStep (k+r) (by omega) (by omega)
  have hFar' : 12*a ≤ dist (shortcutListPoint mid (i-k)) (shortcutListPoint mid (j-k)) := by
    rw [hOldMid (by omega),hOldMid (by omega),Nat.add_sub_of_le hki,Nat.add_sub_of_le (hki.trans hij)]
    exact hFar
  rw [hOld]
  exact shortcutListPackingCount_walkBypass_lt_of_shortcut (p.shortcutSplice k l q) embed
    front mid replacement back ha hNew hShort' hLo hHi hStep' hFar'

#print axioms SimpleGraph.Walk.shortcutSplice_support
#print axioms shortcutGraphPackingCount_strict_of_splice

end KiwiLean.R404
