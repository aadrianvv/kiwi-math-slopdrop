import KiwiLean.S0047.FiniteFourBand
import KiwiLean.S0047.FiniteTwinNineAnchor
import KiwiLean.S0047.FiniteNineBand
import KiwiLean.S0047.FiniteNineCarve

/-! Three marked columns of equal base height. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram ColumnLR
open Contraction Shape Representation
set_option maxHeartbeats 2000000

def TripleCarve (μ : YoungDiagram) : Prop :=
  ∃ (L : List (ℕ×ℕ)) (v : List ℕ), out L = μ ∧
    Cut.RegularCyclicShape 7 (inn L) ∧ (inn L).rowLen 8 ≤ 1 ∧
    wt L = columnShape (6::4::4::v) ∧ v.sum = 11 ∧ ∀ i ∈ v, i ≤ 2

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem triples {n : ℕ} (T : Tableau n (candidate 9 1 2)) {μ : YoungDiagram}
    (V : Tableau n μ) (L : List (ℕ×ℕ)) (target : out L = μ)
    (reg : Cut.RegularCyclicShape 7 (inn L)) (thin : (inn L).rowLen 8 ≤ 1)
    (v : List ℕ) (rows : wt L = columnShape (6::4::4::v))
    (base : v.sum = 11) (limit : ∀ i ∈ v, i ≤ 2) :
    Both (candidate 9 1 2) μ := by
  let u := v.filter (fun i => 0 < i)
  have shape : wt L = columnShape (6::4::4::u) := by
    rw [rows]
    apply eq_of_rows
    intro i
    simp only [u,columnShape_rowLen,List.countP_cons,List.countP_filter]
    congr 3
    apply List.countP_congr
    intro j _
    simp
    omega
  have us : u.sum = v.sum := by
    have E := congrArg YoungDiagram.card (rows.symm.trans shape)
    rw [columnShape_card,columnShape_card,List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons] at E
    omega
  let ps := (2,4)::(2,2)::(2,2)::u.map (fun x => (x,0))
  have first : (ps.map Prod.fst).sum = 17 := by
    simp [ps,List.map_map,Function.comp_def,us,base]
  have second : (ps.map Prod.snd).sum = 2*4 := by
    simp [ps,List.map_map,Function.comp_def]
  have bounded : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ (p.2 ≠ 0 → p.1 = 2) ∧ Even p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨by decide,le_rfl,fun _=>rfl,even_two_mul 2⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨by decide,le_rfl,fun _=>rfl,even_two_mul 1⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨by decide,le_rfl,fun _=>rfl,even_two_mul 1⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,pos⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true pos,limit x m,fun h=>(h rfl).elim,⟨0,rfl⟩⟩
  have count : (ps.filter (fun p => p.2 ≠ 0)).length ≤ 3 := by
    have H : ((u.map (fun x => (x,(0:ℕ)))).filter (fun p => p.2 ≠ 0)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      simp at ok
    unfold ps
    simp only [List.filter_cons,H]
    split_ifs <;>simp
  obtain ⟨qs,perm,away⟩ := FlagColumns.reorder_columns_away ps 2 17 3 first
    (fun p hp => (bounded p hp).2.1) (fun p hp => (bounded p hp).2.2.1) count (by decide)
  have Q : wt L = columnShape (qs.map (fun p => p.1+p.2)) := by
    rw [perm_shape (perm.map _),shape]
    simp [ps,List.map_map,Function.comp_def]
  have S : (wt L).card = candidateBandSize T := by
    rw [Eight.band_size (r:=4) (by decide : 4 ≤ 9) rfl T,rows,columnShape_card,List.sum_cons,List.sum_cons,List.sum_cons]
    omega
  apply realize T V L target reg thin S
  rw [Q]
  intro a
  let t := canonicalTableau (ShortColumns.shape 1 2) (Balance.short_card 1 2)
  obtain ⟨F,Fr,Fc⟩ := columnShape_placement (qs.map (fun p=>p.1+p.2))
  obtain ⟨G,Gr,Gc⟩ := columnShape_placement (qs.map Prod.snd)
  have E := (perm.map Prod.snd).sum_eq.trans second
  have good (p) (hp : p ∈ qs) := bounded p (perm.mem_iff.mp hp)
  apply Double.candidateBandWord_support_of_columns_hook (by decide : 4 ≤ 9) (d:=2) (by decide) T t t qs
    ((perm.map Prod.fst).sum_eq.trans first) E
    (fun p h=>⟨(good p h).1,(good p h).2.1⟩) (fun p h=>(good p h).2.2.1) away
    _ _ ((columnShape_card _).trans E) _ _ F Fr Fc G Gr Gc a
  · apply even_colshape
    intro z hz
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hz
    exact (good p h).2.2.2
  · rw [columnShape_rowLen,(perm.map Prod.snd).countP_eq,List.countP_map]
    have H : ((fun h => decide (0 < h)) ∘ (Prod.snd : ℕ×ℕ → ℕ)) = (fun p => decide (p.2 ≠ 0)) := by
      funext p
      simp [Nat.pos_iff_ne_zero]
    rw [H,List.countP_eq_length_filter]
    omega

#print axioms triples
end
end KiwiLean.S0047.FiniteCore.Nine.Four
