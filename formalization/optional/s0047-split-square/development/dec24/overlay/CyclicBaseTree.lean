import KiwiLean.S0047.CyclicNumericCore
import KiwiLean.S0047.CyclicBaseKernel
import KiwiLean.S0047.StaircaseCyclicInduction

/-! A sound reflected finite-base cover.  The untrusted producer chooses splits,
endpoints and predecessor labels; truth of the Boolean checker yields cyclic
occurrence in both flip sectors of the actual staircase Specht square, not merely
ordinary support, or inequalities on model numbers. -/
namespace KiwiLean.S0047.BaseCert
open OAI.Saxl Cut
noncomputable section

/-- Exactly the signed witnesses requested by this tree, without searching a huge table
by definitional reduction.  Imported proofs discharge each genuine predecessor. -/
def Supported (h : ℕ) : Cover → Prop
  | .fork _ _ a b => Supported h a ∧ Supported h b
  | .one v => ∀p,CodeSupport (h+1) v p
  | .four v => ∀p,CodeSupport h v p
  | .kernel .. | .critical => True

theorem checkTree_sound {h : ℕ} (hm : 1≤h) (tree : Cover) (support : Supported h tree) {μ : YoungDiagram} (reg : RegularCyclicShape (h+2) μ)
    (a : Tableau (staircase (h+2)).card μ) {l u : ℕ → ℕ}
    (b : Between (tri (h+2)) μ.rowLen l u) (ok : checkTree (h+2) (fun _=>true) (fun _=>true) l u tree=true) :
    ∀p,HasSignedCyclic a p := by
  have E : μ.card = (staircase (h+2)).card := by simpa using (Fintype.card_congr a).symm
  have N : μ.card=tri (h+2) := E.trans (staircase_card _)
  have total : mass (tri (h+2)) μ.rowLen=tri (h+2) := (physical_mass μ N.le).trans N
  induction tree generalizing l u with
  | fork i k left right ihL ihR =>
    change (_ && _)=true at ok
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp ok
    by_cases v : μ.rowLen i≤k
    · exact ihL support.1 (upper_between μ.rowLen_anti b v) hl
    · exact ihR support.2 (lower_between μ.rowLen_anti b (by omega : k+1≤μ.rowLen i)) hr
  | kernel j x y =>
    simp only [checkTree,Bool.and_eq_true_iff] at ok
    apply kernel_of_checked a (tighten μ.rowLen_anti total b ok.1.1 ok.1.2) ok.2
  | critical =>
    simp only [checkTree,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    have big := ok.1.1.1
    have x := needLow_sound μ.rowLen_anti total b (by omega : 0<tri (h+2)) ok.1.1.2
    have y := needHigh_sound μ.rowLen_anti total b (by omega : 0<tri (h+2)) ok.1.2
    have z := needHigh_sound μ.rowLen_anti total b big ok.2
    exfalso
    rcases reg.2.2 with thick|unmatched
    · have := YoungDiagram.mem_iff_lt_rowLen.mp thick
      omega
    · exact unmatched (Nat.le_antisymm y x)
  | one v =>
    change (true && _)=true at ok
    exact fun p=>one_of_checked (support p) a b (Bool.and_eq_true_iff.mp ok).2
  | four v =>
    change (true && _)=true at ok
    exact four_of_checked hm support a b (Bool.and_eq_true_iff.mp ok).2

theorem level_of_tree {h : ℕ} (hm : 1≤h) (tree : Cover) (support : Supported h tree)
    (ok : checkTree (h+2) (fun _=>true) (fun _=>true) startLo (fun _=>tri (h+2)) tree=true) :
    CyclicRegularLevel (h+2) := by
  intro μ g a
  have E : μ.card = (staircase (h+2)).card := by simpa using (Fintype.card_congr a).symm
  have N := E.trans (staircase_card (h+2))
  have top : 1<μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp g.2.1
  have third : 0<μ.rowLen 2 := YoungDiagram.mem_iff_lt_rowLen.mp g.1
  have area := rowPrefix_le_card μ 1
  simp only [rowPrefix,Finset.sum_range_one] at area
  apply checkTree_sound hm tree support g a _ ok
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

#print axioms checkTree_sound
#print axioms level_of_tree
end
end KiwiLean.S0047.BaseCert
