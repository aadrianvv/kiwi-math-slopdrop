import KiwiLean.S0047.ProtectedBandInduction
/-! Width-sensitive stabilization under an arbitrary four-strip chain.
With at least one free residual cell, preserve a square; if exactly one
cell is free and the base is a column, make the two-wide hook instead.
This avoids any unproved sorted-skew coverage claim. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl Finset
open scoped Classical

def RegularCyclicShape (m:ℕ) (μ:YoungDiagram):Prop:=
  (2,0)∈μ ∧ (0,1)∈μ ∧ ((1,1)∈μ ∨ μ.rowLen 0≠m)

def boxAugment (μ:YoungDiagram) (x:ℕ×ℕ) (h:∀y≤x,y≠x→y∈μ):YoungDiagram where
  cells:=insert x μ.cells
  isLowerSet:=by
    intro b a ab hb
    rcases mem_insert.mp hb with eqb|bμ
    · subst b;by_cases eq:a=x
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (h a ab eq))
    · exact mem_insert.mpr (Or.inr (μ.isLowerSet ab bμ))

theorem mem_boxAugment {μ x h y}:y∈boxAugment μ x h ↔ y=x ∨ y∈μ:=Finset.mem_insert
theorem le_boxAugment (μ x h):μ≤boxAugment μ x h:=fun _z hz=>mem_boxAugment.mpr (Or.inr hz)
theorem boxAugment_le {μ ν x h} (u:μ≤ν) (xx:x∈ν):boxAugment μ x h≤ν:=by
  intro b hb;rcases mem_boxAugment.mp hb with rfl|hh;exact xx;exact u hh
theorem card_boxAugment {μ x h} (no:x∉μ):(boxAugment μ x h).card=μ.card+1:=card_insert_of_notMem no

lemma may_add_top {μ:YoungDiagram} (base:(2,0)∈μ):∀z≤(0,1),z≠(0,1)→z∈μ:=by
  rintro ⟨i,l⟩ il no
  have I:i≤0:=il.1;have L:l≤1:=il.2
  have :l=0:=by by_contra x;apply no;apply Prod.ext <;> dsimp <;> omega
  exact μ.up_left_mem (by omega) (by omega) base

lemma may_add_square {μ:YoungDiagram} (base:(2,0)∈μ) (top:(0,1)∈μ):∀z≤(1,1),z≠(1,1)→z∈μ:=by
  rintro ⟨i,l⟩ il no
  have I:i≤1:=il.1;have L:l≤1:=il.2
  by_cases zero:l=0
  · exact μ.up_left_mem (by omega) (by omega) base
  have :i=0:=by by_contra x;apply no;apply Prod.ext <;> dsimp <;> omega
  exact μ.up_left_mem (by omega) (by omega) top

theorem choose_thick_between {α μ:YoungDiagram} {k h:ℕ} (hm:3≤h) (small:α≤μ)
    (base:(2,0)∈α) (square:(1,1)∈μ) (budget:α.card<k) (cap:k≤μ.card):
    ∃ν:YoungDiagram, α≤ν ∧ ν≤μ ∧ ν.card=k ∧ RegularCyclicShape h ν:=by
  have finish(β:YoungDiagram)(ab:α≤β)(bm:β≤μ)(fit:β.card≤k)(keep:(1,1)∈β):
      ∃ν:YoungDiagram, α≤ν ∧ ν≤μ ∧ ν.card=k ∧ RegularCyclicShape h ν:=by
    obtain ⟨ν,bv,vm,c⟩:=resize_between bm k fit cap
    exact ⟨ν,ab.trans bv,vm,c,(ab.trans bv) base,bv (β.up_left_mem (by decide) le_rfl keep),Or.inl (bv keep)⟩
  by_cases done:(1,1)∈α
  · exact finish α le_rfl small budget.le done
  by_cases top:(0,1)∈α
  · let β:=boxAugment α (1,1) (may_add_square base top)
    have E:β.card=α.card+1:=card_boxAugment done
    exact finish β (le_boxAugment _ _ _) (boxAugment_le small square) (by omega) (mem_boxAugment.mpr (Or.inl rfl))
  let β:=boxAugment α (0,1) (may_add_top base)
  have ab:α≤β:=le_boxAugment _ _ _
  have bm:β≤μ:=boxAugment_le small (μ.up_left_mem (by decide) le_rfl square)
  have count:β.card=α.card+1:=card_boxAugment top
  have topβ:(0,1)∈β:=mem_boxAugment.mpr (Or.inl rfl)
  by_cases eq:β.card=k
  · have no:(0,2)∉β:=by
      intro q
      rcases mem_boxAugment.mp q with bad|a
      · exact (by decide:(0,2)≠(0,1)) bad
      · exact top (α.up_left_mem le_rfl (by decide) a)
    have W:=YoungDiagram.mem_iff_lt_rowLen.mp topβ
    have X:¬2<β.rowLen 0:=fun v=>no (YoungDiagram.mem_iff_lt_rowLen.mpr v)
    exact ⟨β,ab,bm,eq,ab base,topβ,Or.inr (by omega)⟩
  let γ:=boxAugment β (1,1) (may_add_square (ab base) topβ)
  have no:(1,1)∉β:=by
    intro q;rcases mem_boxAugment.mp q with bad|a
    · exact (by decide:(1,1)≠(0,1)) bad
    · exact done a
  have E:γ.card=β.card+1:=card_boxAugment no
  exact finish γ (ab.trans (le_boxAugment _ _ _)) (boxAugment_le bm square) (by omega)
    (mem_boxAugment.mpr (Or.inl rfl))

theorem all_two_band_safe {m:ℕ} (hm:3≤m) {μ:YoungDiagram} (t:Tableau (staircase (m+2)).card μ)
    (tall:(6,0)∈μ) (square:(1,1)∈μ) (rich:2*m+4≤rowPrefix μ 4)
    (IH:∀ν:YoungDiagram, RegularCyclicShape m ν→∀r:Tableau (staircase m).card ν,∀p:Bool,HasSignedCyclic r p):
    ∀p:Bool,HasSignedCyclic t p:=by
  have H:μ.card=(staircase (m+2)).card:=by simpa using (Fintype.card_congr t).symm
  have deg:μ.card=(staircase m).card+(2*m+3):=by rw [H,staircase_card_succ,staircase_card_succ];omega
  have base:(2,0)∈shaveRows μ 4:=shave_mem.mpr tall
  have D:=shave_card_prefix μ 4
  obtain ⟨ν,a,b,size,good⟩:=choose_thick_between hm (shave_le μ 4) base square
    (by omega:(shaveRows μ 4).card<(staircase m).card) (by omega)
  obtain ⟨bs,len,chain⟩:=bounded_strip_chain 4 b a
  let r:=canonicalTableau ν size
  exact double_two_band_cut m (by omega) t r chain len.le (IH ν good r)
#print axioms choose_thick_between
#print axioms all_two_band_safe
end
end KiwiLean.S0047.Cut
