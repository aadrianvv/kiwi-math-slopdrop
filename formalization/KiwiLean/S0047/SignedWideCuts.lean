import KiwiLean.S0047.NarrowLeadingCapacity
import KiwiLean.S0047.SignedWideReserve
import Mathlib.Tactic
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl Finset
open scoped Classical BigOperators

theorem rows_bound (μ:YoungDiagram):μ.card≤μ.colLen 0*μ.rowLen 0:=by
  rw [←NarrowGate.total_rows μ]
  calc _≤∑_i:Fin (μ.colLen 0),μ.rowLen 0:=sum_le_sum (s:=univ) (fun (i:Fin (μ.colLen 0)) _=>μ.rowLen_anti 0 i.val (by omega))
       _=_:=by simp

theorem prefix_four (μ:YoungDiagram):rowPrefix μ 4=μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3:=by
  simp [rowPrefix,Finset.sum_range_succ]

theorem wide_two_band {h:ℕ} (hm:8≤h) {μ:YoungDiagram} (t:Tableau (staircase (h+2)).card μ)
    (wide:μ.rowLen 0≤h+1) (rich:2*h+4≤rowPrefix μ 4)
    (IH:∀ν:YoungDiagram, RegularCyclicShape h ν→∀r:Tableau (staircase h).card ν,∀p:Bool,HasSignedCyclic r p):
    ∀p:Bool,HasSignedCyclic t p:=by
  have E:μ.card=(staircase (h+2)).card:=by simpa using (Fintype.card_congr t).symm
  have X:=staircase_card_double (h+2)
  have A:=rows_bound μ
  have H:7≤μ.colLen 0:=by
    by_contra! no
    have B:=Nat.mul_le_mul (show μ.colLen 0≤6 by omega) wide
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hm
    nlinarith only [E,X,A,B,Nat.zero_le (u*u),Nat.zero_le u]
  have s4:=prefix_four μ
  have b:=μ.rowLen_anti 1 2 (by decide)
  have c:=μ.rowLen_anti 1 3 (by decide)
  exact all_two_band_safe (by omega) t (YoungDiagram.mem_iff_lt_colLen.mpr H)
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)) rich IH

lemma add_third_row {ν:YoungDiagram} (two:(1,0)∈ν):∀z≤(2,0),z≠(2,0)→z∈ν:=by
  rintro ⟨i,l⟩ il no
  have L:l≤0:=il.2;have I:i≤2:=il.1
  have small:i≤1:=by by_contra s;apply no;apply Prod.ext <;> dsimp <;> omega
  exact ν.up_left_mem small (by omega) two

theorem wide_nonsingular_cut {h:ℕ} (hm:9≤h) {μ:YoungDiagram} (t:Tableau (staircase (h+1)).card μ)
    (rich:h+1<μ.rowLen 0) (tall:(2,0)∈μ) (square:(1,1)∈μ)
    (IH:∀ν:YoungDiagram, RegularCyclicShape h ν→∀r:Tableau (staircase h).card ν,∀p:Bool,HasSignedCyclic r p):
    ∀p:Bool,HasSignedCyclic t p:=by
  let z:=shaveRows μ 1
  let k:=(staircase h).card
  have H:μ.card=(staircase (h+1)).card:=by simpa using (Fintype.card_congr t).symm
  have E:μ.card=k+(h+1):=by rw [H,staircase_card_succ]
  have Z:z.card+μ.rowLen 0=μ.card:=by simpa [z,rowPrefix] using shave_card_prefix μ 1
  have pack(α:YoungDiagram)(za:z≤α)(aa:α≤μ)(base:(2,0)∈α)(budget:α.card<k):∀p:Bool,HasSignedCyclic t p:=by
    obtain ⟨ν,av,vm,c,g⟩:=choose_thick_between (by omega:3≤h) aa base square budget (by omega)
    let r:=canonicalTableau ν c
    intro p;exact signed_horizontal_cut h t r (strip_of_shave vm (za.trans av)) p (IH ν g r p)
  by_cases present:(2,0)∈z
  · exact pack z le_rfl (shave_le _ _) present (by omega)
  have short:μ.colLen 0≤3:=by
    have N:(3,0)∉μ:=fun h=>present (shave_mem.mpr h)
    by_contra! e
    exact N (YoungDiagram.mem_iff_lt_colLen.mpr e)
  have area:=rows_bound μ
  have width:h+2<μ.rowLen 0:=by
    by_contra! no
    have B:=Nat.mul_le_mul short no
    have X:=staircase_card_double (h+1)
    have S:=Nat.mul_le_mul_right h hm
    nlinarith only [area,B,H,X,S,hm]
  let α:=boxAugment z (2,0) (add_third_row (shave_mem.mpr tall))
  have A:α.card=z.card+1:=card_boxAugment present
  exact pack α (le_boxAugment _ _ _) (boxAugment_le (shave_le _ _) tall) (mem_boxAugment.mpr (Or.inl rfl)) (by omega)

#print axioms wide_two_band
#print axioms wide_nonsingular_cut
end
end KiwiLean.S0047.Cut
