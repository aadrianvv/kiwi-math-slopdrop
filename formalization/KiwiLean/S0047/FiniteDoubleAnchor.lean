import KiwiLean.S0047.FiniteDoubleBand
import KiwiLean.S0047.FiniteEightTwins

/-! The two-cell arm at index eight uses the transposed extra shape. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram ColumnLR
open Contraction Shape Representation
set_option maxHeartbeats 2000000

theorem flip_two : (ShortColumns.shape 0 2).transpose = ShortColumns.shape (2/2) (2%2) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_transpose]
  simp only [Prod.swap_prod_mk,ShortColumns.mem_shape]
  omega

theorem band_size {n M b δ r : ℕ} (hM : 4 ≤ M)
    (er : r = 2*b+δ) (t : Tableau n (candidate M b δ)) :
    candidateBandSize t = 2*M-1+2*r := by
  let s := canonicalTableau (ShortColumns.shape b δ) ((Balance.short_card b δ).trans er.symm)
  simpa only [Fintype.card_fin,Fintype.card_sum] using Fintype.card_congr (candidateBandSplit hM t s s)

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem anchor_flip {n b δ r d : ℕ} (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (er : r = 2*b+δ) (_rp : 0 < r)
    (du : d ≤ 4) (dp : 0 < d) (T : Tableau n (candidate 8 b δ)) {μ : YoungDiagram}
    (V : Tableau n μ) (L : List (ℕ×ℕ)) (target : out L = μ)
    (reg : Cut.RegularCyclicShape 6 (inn L)) (thin : (inn L).rowLen 5 ≤ 1)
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
    rw [band_size (by decide : 4 ≤ 8) er T,rows,columnShape_card,List.sum_cons]
    omega
  apply realize T V L target reg thin S
  rw [Q]
  intro a
  let t := canonicalTableau (ShortColumns.shape b δ) ((Balance.short_card _ _).trans er.symm)
  obtain ⟨F,Fr,Fc⟩ := columnShape_placement (qs.map (fun p=>p.1+p.2))
  obtain ⟨G,Gr,Gc⟩ := columnShape_placement (qs.map Prod.snd)
  have E := (perm.map Prod.snd).sum_eq.trans second
  have good (p) (hp : p ∈ qs) := bounded p (perm.mem_iff.mp hp)
  apply Double.candidateBandWord_support_of_columns (by decide : 4 ≤ 8) flip du T t t qs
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

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem anchor_six_flip {n b δ r d : ℕ} (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (er : r = 2*b+δ) (_rp : 0 < r)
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
    rw [band_size (by decide : 4 ≤ 8) er T,rows,columnShape_card,List.sum_cons]
    omega
  apply realize_six T V L target reg thin S
  rw [Q]
  intro a
  let t := canonicalTableau (ShortColumns.shape b δ) ((Balance.short_card _ _).trans er.symm)
  obtain ⟨F,Fr,Fc⟩ := columnShape_placement (qs.map (fun p=>p.1+p.2))
  obtain ⟨G,Gr,Gc⟩ := columnShape_placement (qs.map Prod.snd)
  have E := (perm.map Prod.snd).sum_eq.trans second
  have good (p) (hp : p ∈ qs) := bounded p (perm.mem_iff.mp hp)
  apply Double.candidateBandWord_support_of_columns (by decide : 4 ≤ 8) flip du T t t qs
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

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem twins_flip {n b δ r d : ℕ} (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (er : r = 2*b+δ) (rp : 2 ≤ r)
    (du : d ≤ 3) (dp : 0 < d) (T : Tableau n (candidate 8 b δ)) {μ : YoungDiagram}
    (V : Tableau n μ) (L : List (ℕ×ℕ)) (target : out L = μ)
    (reg : Cut.RegularCyclicShape 6 (inn L)) (thin : (inn L).rowLen 6 = 0)
    (v : List ℕ) (rows : wt L = columnShape ((d+2*(r-1))::(d+2)::v))
    (base : d+(d+v.sum) = 15) (limit : ∀ i ∈ v, i ≤ d)
    (path : d ≤ 2 ∨ ∃ l, v=2::2::l) :
    Both (candidate 8 b δ) μ := by
  let u := v.filter (fun i => 0 < i)
  have shape : wt L = columnShape ((d+2*(r-1))::(d+2)::u) := by
    rw [rows]
    apply eq_of_rows
    intro i
    simp only [u,columnShape_rowLen,List.countP_cons,List.countP_filter]
    congr 2
    apply List.countP_congr
    intro j _
    simp
    omega
  have us : u.sum = v.sum := by
    have E := congrArg YoungDiagram.card (rows.symm.trans shape)
    rw [columnShape_card,columnShape_card,List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons] at E
    omega
  let ps := (d,2*(r-1))::(d,2)::u.map (fun x => (x,0))
  have first : (ps.map Prod.fst).sum = 15 := by
    simpa [ps,List.map_map,Function.comp_def,us] using base
  have second : (ps.map Prod.snd).sum = 2*r := by
    simp [ps,List.map_map,Function.comp_def]
    omega
  have bounded : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d) ∧ Even p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨dp,le_rfl,fun _=>rfl,even_two_mul (r-1)⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨dp,le_rfl,fun _=>rfl,⟨1,rfl⟩⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,pos⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true pos,limit x m,fun h=>(h rfl).elim,⟨0,rfl⟩⟩
  have count : (ps.filter (fun p => p.2 ≠ 0)).length ≤ 2 := by
    have H : ((u.map (fun x => (x,(0:ℕ)))).filter (fun p => p.2 ≠ 0)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      simp at ok
    unfold ps
    simp only [List.filter_cons,H]
    split_ifs <;>simp
  have reorder : ∃ qs : List (ℕ×ℕ), qs.Perm ps ∧ FlagColumns.columnsAway 15 qs 0 := by
    rcases path with P|⟨l,rfl⟩
    · exact FlagColumns.reorder_columns_away ps d 15 2 first
        (fun p hp => (bounded p hp).2.1) (fun p hp => (bounded p hp).2.2.1) count (by omega)
    let w := (l.filter (fun i => 0 < i)).map (fun i => (i,(0:ℕ)))
    refine ⟨(2,0)::(2,0)::(d,2*(r-1))::(d,2)::w,?_,?_⟩
    · exact (List.perm_append_comm (l₁:=[(2,0),(2,0)]) (l₂:=[(d,2*(r-1)),(d,2)])).append_right w
    have H (j : ℕ) := FlagColumns.columnsAway_of_zero 15 w (by
      intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      rfl) j
    rw [FlagColumns.columnsAway, FlagColumns.columnsAway, FlagColumns.columnsAway, FlagColumns.columnsAway]
    exact ⟨by omega,by omega,by omega,by omega,H _⟩
  obtain ⟨qs,perm,away⟩ := reorder
  have Q : wt L = columnShape (qs.map (fun p => p.1+p.2)) := by
    rw [perm_shape (perm.map _),shape]
    simp [ps,List.map_map,Function.comp_def]
  have S : (wt L).card = candidateBandSize T := by
    rw [band_size (by decide : 4 ≤ 8) er T,rows,columnShape_card,List.sum_cons,List.sum_cons]
    omega
  apply realize_six T V L target reg thin S
  rw [Q]
  intro a
  let t := canonicalTableau (ShortColumns.shape b δ) ((Balance.short_card _ _).trans er.symm)
  obtain ⟨F,Fr,Fc⟩ := columnShape_placement (qs.map (fun p=>p.1+p.2))
  obtain ⟨G,Gr,Gc⟩ := columnShape_placement (qs.map Prod.snd)
  have E := (perm.map Prod.snd).sum_eq.trans second
  have good (p) (hp : p ∈ qs) := bounded p (perm.mem_iff.mp hp)
  apply Double.candidateBandWord_support_of_columns (by decide : 4 ≤ 8) flip (d:=d) (by omega) T t t qs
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

#print axioms anchor_flip
#print axioms anchor_six_flip
#print axioms twins_flip
end
end KiwiLean.S0047.FiniteCore.Eight
