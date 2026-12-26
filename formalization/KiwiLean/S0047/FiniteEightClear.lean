import KiwiLean.S0047.FiniteEightBand
import KiwiLean.S0047.FiniteEightCarve

/-! No excluded cyclic leaf has six or fewer rows. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram ColumnLR
open Contraction Shape Representation
set_option maxHeartbeats 2000000

theorem clear_six {μ : YoungDiagram} (h : μ.rowLen 6 = 0) :
    μ.rowLens ∉ BaseCert.Six.exceptions := by
  intro mem
  have E : ∀ v ∈ BaseCert.Six.exceptions, 1 ≤ readRow v 6 := by decide +kernel
  have := E _ mem
  rw [readRow_rowLens] at this
  omega

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem realize_six {n b δ : ℕ} (T : Tableau n (candidate 8 b δ)) {μ : YoungDiagram}
    (V : Tableau n μ) (L : List (ℕ×ℕ)) (target : out L = μ)
    (reg : Cut.RegularCyclicShape 6 (inn L)) (thin : (inn L).rowLen 6 = 0)
    (size : (wt L).card = candidateBandSize T)
    (band : ∀ u : Tableau (candidateBandSize T) (wt L),
      ∃ f : IntertwiningMap (spechtRep u)
        (cyclic (wordRep _ _) (candidateBandWord (by decide : 4 ≤ 8) T)).toRepresentation, f ≠ 0) :
    Both (candidate 8 b δ) μ := by
  have ns : μ.card = n := by simpa using (Fintype.card_congr V).symm
  have ts : (inn L).card = (staircase (8-2)).card := by
    have H := (Classical.choice (column_lr L)).card_eq
    rw [target,size,ns] at H
    have G := candidateBandSize_add T
    omega
  let a := (inn L).toPartition ts
  let c := (wt L).toPartition size
  let z := μ.toPartition ns
  have A : partitionDiagram a = inn L := YoungDiagram.ofPartition_toPartition _
  have B : partitionDiagram c = wt L := YoungDiagram.ofPartition_toPartition _
  have Z : partitionDiagram z = μ := YoungDiagram.ofPartition_toPartition _
  have cy := BaseCert.Six.guarded (μ:=partitionDiagram a) (A.symm ▸ reg)
    (A.symm ▸ clear_six thin) (partitionTableau a)
  rw [←B] at band
  have G := marked_column_signed (by decide : 4 ≤ 8) T a c z L A B (Z.trans target.symm)
    cy (band (partitionTableau c))
  intro p
  apply Occurs.from_one T V
  rw [←signedMultiplicity_shape rfl Z T T (partitionTableau z) V p]
  exact G p

def SixCarve (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : List (ℕ×ℕ)) (v : List ℕ), d ≤ 4 ∧ 0 < d ∧ out L = μ ∧
    Cut.RegularCyclicShape 6 (inn L) ∧ (inn L).rowLen 6 = 0 ∧
    wt L = columnShape ((d+2*r)::v) ∧ d+v.sum = 15 ∧ ∀ i ∈ v, i ≤ d

theorem six_inn {l : List ℕ} (limit : ∀ i ∈ l, i ≤ 6) :
    (columnShape l).rowLen 6 = 0 := by
  rw [columnShape_rowLen]
  apply List.countP_eq_zero.mpr
  intro i hi
  simp [limit i hi]

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem anchor_six {n b δ r d : ℕ} (de : δ ≤ 1) (er : r = 2*b+δ) (_rp : 0 < r)
    (du : d ≤ 4) (dp : 0 < d) (T : Tableau n (candidate 8 b δ)) {μ : YoungDiagram}
    (V : Tableau n μ) (L : List (ℕ×ℕ)) (target : out L = μ)
    (reg : Cut.RegularCyclicShape 6 (inn L)) (thin : (inn L).rowLen 6 = 0)
    (v : List ℕ) (rows : wt L = columnShape ((d+2*r)::v))
    (base : d+v.sum = 15) (limit : ∀ i ∈ v, i ≤ d) :
    Both (candidate 8 b δ) μ := by
  let u := v.filter (fun i => 0 < i)
  have shape : wt L = columnShape ((d+2*r)::u) := by
    rw [rows]
    apply eq_of_rows
    intro i
    simp only [u,columnShape_rowLen,List.countP_cons,List.countP_filter]
    congr 1
    apply List.countP_congr
    intro j _
    simp
    omega
  have us : u.sum = v.sum := by
    have E := congrArg YoungDiagram.card (rows.symm.trans shape)
    rw [columnShape_card,columnShape_card,List.sum_cons,List.sum_cons] at E
    omega
  let ps := (d,2*r)::u.map (fun x => (x,0))
  have first : (ps.map Prod.fst).sum = 15 := by
    simpa [ps,List.map_map,Function.comp_def,us] using base
  have second : (ps.map Prod.snd).sum = 2*r := by
    simp [ps,List.map_map,Function.comp_def]
  have bounded : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d) ∧ Even p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨dp,le_rfl,fun _=>rfl,even_two_mul r⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,pos⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true pos,limit x m,fun h=>(h rfl).elim,⟨0,rfl⟩⟩
  have count : (ps.filter (fun p => p.2 ≠ 0)).length ≤ 1 := by
    have H : ((u.map (fun x => (x,(0:ℕ)))).filter (fun p => p.2 ≠ 0)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      simp at ok
    unfold ps
    rw [List.filter_cons,H]
    split <;>simp
  obtain ⟨qs,perm,away⟩ := FlagColumns.reorder_columns_away ps d 15 1 first
    (fun p hp => (bounded p hp).2.1) (fun p hp => (bounded p hp).2.2.1) count (by omega)
  have Q : wt L = columnShape (qs.map (fun p => p.1+p.2)) := by
    rw [perm_shape (perm.map _),shape]
    simp [ps,List.map_map,Function.comp_def]
  have S : (wt L).card = candidateBandSize T := by
    rw [candidateBandSize_eq (by decide : 4 ≤ 8) de er T,rows,columnShape_card,List.sum_cons]
    omega
  apply realize_six T V L target reg thin S
  rw [Q]
  intro a
  let t := canonicalTableau (ShortColumns.shape b δ) ((ShortColumns.card _ _ de).trans er.symm)
  obtain ⟨F,Fr,Fc⟩ := columnShape_placement (qs.map (fun p=>p.1+p.2))
  obtain ⟨G,Gr,Gc⟩ := columnShape_placement (qs.map Prod.snd)
  have E := (perm.map Prod.snd).sum_eq.trans second
  have good (p) (hp : p ∈ qs) := bounded p (perm.mem_iff.mp hp)
  apply candidateBandWord_support_of_columns (by decide : 4 ≤ 8) de er du T t t qs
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

#print axioms anchor_six
end
end KiwiLean.S0047.FiniteCore.Eight
