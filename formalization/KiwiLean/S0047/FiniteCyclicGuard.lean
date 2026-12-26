import KiwiLean.S0047.CyclicBaseTree

/-! A cyclic cover that records explicit single-diagram exceptions.
Each exceptional leaf is tightened on both sides to the same valid
row list before the corresponding exclusion is used. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
open OAI.Saxl Cut YoungDiagram
set_option maxHeartbeats 1500000

def guardTree (m : ℕ) (skip : List (List ℕ)) (l u : ℕ → ℕ) : Cover → Bool
  | .fork i k left right =>
    guardTree m skip l (upperCut u i k) left &&
      guardTree m skip (lowerCut l i (k+1)) u right
  | .kernel j x y =>
    if j=0 then
      fitsLower (tri m) (tri m) l u (readRow x) &&
      fitsUpper (tri m) (tri m) l u (readRow x) &&
      validCode (tri m) x && decide (x ∈ skip)
    else checkTree m (fun _=>true) (fun _=>true) l u (.kernel j x y)
  | leaf => checkTree m (fun _=>true) (fun _=>true) l u leaf

theorem guard_sound {h : ℕ} (hm : 1 ≤ h) (skip : List (List ℕ)) (tree : Cover)
    (support : Supported h tree) {μ : YoungDiagram} (reg : RegularCyclicShape (h+2) μ)
    (outside : μ.rowLens ∉ skip) (a : Tableau (staircase (h+2)).card μ) {l u : ℕ → ℕ}
    (b : Between (tri (h+2)) μ.rowLen l u) (ok : guardTree (h+2) skip l u tree=true) :
    ∀ p, HasSignedCyclic a p := by
  have E : μ.card = (staircase (h+2)).card := by simpa using (Fintype.card_congr a).symm
  have N : μ.card = tri (h+2) := E.trans (staircase_card _)
  have total : mass (tri (h+2)) μ.rowLen = tri (h+2) := (physical_mass μ N.le).trans N
  induction tree generalizing l u with
  | fork i k left right ihL ihR =>
    change (_ && _)=true at ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases v : μ.rowLen i ≤ k
    · exact ihL support.1 (upper_between μ.rowLen_anti b v) hl
    exact ihR support.2 (lower_between μ.rowLen_anti b (by omega : k+1 ≤ μ.rowLen i)) hr
  | kernel j x y =>
    by_cases normal : j ≠ 0
    · exact checkTree_sound hm (.kernel j x y) support reg a b (by simpa only [guardTree,ite_eq_right normal] using ok)
    simp only [guardTree,show j=0 by omega,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨low,high⟩,valid⟩,mem⟩ := ok
    obtain ⟨ν,rows,size⟩ := realize (m:=h+2) valid
    have H := tighten μ.rowLen_anti total b low high
    have eq : μ = ν := by
      ext ⟨i,k⟩
      change (i,k) ∈ μ ↔ (i,k) ∈ ν
      rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen]
      by_cases small : i < tri (h+2)
      · have P := H i small
        rw [←rows,readRow_rowLens] at P
        omega
      rw [physical_zero μ N.le _ (by omega),physical_zero ν (size.trans (staircase_card _)).le _ (Nat.le_of_not_gt small)]
    exact (outside (by rw [eq,rows];exact mem)).elim
  | critical => exact checkTree_sound hm .critical support reg a b ok
  | one v => exact checkTree_sound hm (.one v) support reg a b ok
  | four v => exact checkTree_sound hm (.four v) support reg a b ok

theorem guarded_level {h : ℕ} (hm : 1 ≤ h) (skip : List (List ℕ)) (tree : Cover)
    (support : Supported h tree)
    (ok : guardTree (h+2) skip startLo (fun _=>tri (h+2)) tree=true)
    {μ : YoungDiagram} (reg : RegularCyclicShape (h+2) μ) (outside : μ.rowLens ∉ skip)
    (a : Tableau (staircase (h+2)).card μ) : ∀ p,HasSignedCyclic a p := by
  have E : μ.card = (staircase (h+2)).card := by simpa using (Fintype.card_congr a).symm
  have N := E.trans (staircase_card (h+2))
  have top : 1 < μ.rowLen 0 := mem_iff_lt_rowLen.mp reg.2.1
  have third : 0 < μ.rowLen 2 := mem_iff_lt_rowLen.mp reg.1
  have area := rowPrefix_le_card μ 1
  simp only [rowPrefix,Finset.sum_range_one] at area
  apply guard_sound hm skip tree support reg outside a _ ok
  intro i _
  constructor
  · unfold startLo
    split
    next hi => subst i;omega
    next _ =>
      split
      next small => have := μ.rowLen_anti i 2 small;omega
      next _ => omega
  · exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans (area.trans N.le)

#print axioms guarded_level
end
end KiwiLean.S0047.BaseCert
