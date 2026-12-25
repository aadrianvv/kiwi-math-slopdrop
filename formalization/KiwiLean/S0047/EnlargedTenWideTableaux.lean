import KiwiLean.S0047.EnlargedTenWideActual
import KiwiLean.S0047.EnlargedTwelveColumnChain

/-! Literal tableaux for all index-ten targets of width at least twenty
with the two nonhook cells. The marked case has a particularly simple
weight: a row of length nineteen above an even-column diagram of width
at most eight. Both alternatives leave a regular staircase-eight target. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked
open ShortTail Greedy TwelveResidual YoungDiagram ColumnLR Shape Shape.ArmPacket

def MarkedWeight (r : ℕ) (s : YoungDiagram) : Prop :=
  s.card = 19+2*r ∧ s.rowLen 0 = 19 ∧
  ∃ η : YoungDiagram, η.card = 2*r ∧ η.rowLen 0 ≤ 8 ∧
    (∀ i, Even (η.colLen i)) ∧ ∀ j, s.rowLen (j+1) = η.rowLen j

def Route (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ τ : YoungDiagram, τ.card = (staircase 8).card ∧ Cut.RegularCyclicShape 8 τ ∧
    ((∃ s, MarkedWeight r s ∧ Nonempty (TauCeti.LRTableau τ μ s)) ∨
     (∃ υ ν, ArmTarget r υ ∧ PieriChain (hAdd τ υ) ν (Demand.palette 10 8 r) ∧ Pieri ν μ (r%2)))

private theorem rows_eq (α β : YoungDiagram) (a b : ℕ)
    (H : ∀ i, a < α.colLen i ↔ b < β.colLen i) : α.rowLen a = β.rowLen b := by
  have E (i : ℕ) : i < α.rowLen a ↔ i < β.rowLen b := by
    rw [←mem_iff_lt_rowLen,←mem_iff_lt_rowLen,mem_iff_lt_colLen,mem_iff_lt_colLen]
    exact H i
  have A := E (α.rowLen a)
  have B := E (β.rowLen b)
  omega

theorem marked_route {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r)
    (B : Band μ r) : Route μ r := by
  obtain ⟨x,y,l,orig,cross,room⟩ := B
  obtain ⟨π,η,s,inc,base,extra,total,cols,cap,ev,width,full⟩ :=
    band_subdiagram_allocation _ 19 r 1 8 cross (by decide) room
  have first : s.rowLen 0 = 19 := by
    have H := rowPrefix_eq_card π (cap 0)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,base] at H
    exact (rows_eq s π 0 0 (by intro i;rw [cols];have := full i;omega)).trans H
  have rest (j : ℕ) : s.rowLen (j+1) = η.rowLen j := by
    apply rows_eq
    intro i
    rw [cols]
    have := cap i
    have := full i
    omega
  obtain ⟨L,wt,out,reg⟩ := reserved_band_columns 8 x y l s inc
  have lr := ColumnLR.column_lr L
  rw [wt,out,←orig] at lr
  have mass := (Classical.choice lr).card_eq
  rw [size,total] at mass
  exact ⟨ColumnLR.inn L,by rw [staircase_card];change _ = 36;omega,reg,
    Or.inl ⟨s,⟨total,first,η,extra,width,ev,rest⟩,lr⟩⟩

theorem direct_route {μ : YoungDiagram} {r : ℕ} (D : Direct μ r) : Route μ r := by
  obtain ⟨a,b,B,mid,raw,ys,one,two,ml,full,budget,pos,F,M,U,P,dummy,total,cuts⟩ := D
  let top := (a-3)::(b-2)::mid
  let xs := skipColumn raw (paritySkip r)
  let L := slots top xs ys
  let z := deleted r raw
  let ds := Demand.palette 10 8 r
  have lead : μ.transpose.rowLens.take 8 = a::b::mid := by
    rw [←full]
    change ((a::b::mid)++raw).take 8 = _
    exact List.take_left' (by simp [ml])
  have tail : μ.transpose.rowLens.drop 8 = raw := by
    rw [←full]
    change ((a::b::mid)++raw).drop 8 = _
    exact List.drop_left' (by simp [ml])
  have target : layout (targetReal z L) = μ := by
    have E := literal_target (r:=r) μ mid ys lead one two (by rw [tail];exact F)
    dsimp only at E
    rw [tail] at E
    exact E
  obtain ⟨V,dem,cap,sat,waste⟩ := Medium.pack_lists ds.get top xs ys dummy
    (by rw [Demand.sum_get];exact total) cuts
  let τ := columnShape (restoreBottom (z-r%2) (dummyLoads L V))
  let bot := bottomReal z (r%2) L V
  let last := fun j => bot j + blockLoad (bitsOf V) 0 ds.length j
  have len : 2 ≤ L.length := by simp [L,slots,top,List.length_zip]; omega
  have front (i : Fin L.length) (h : i.val < 2) : (L.get i).2 = 0 := by
    obtain ⟨i,hi⟩ := i
    change i < 2 at h
    interval_cases i <;> rfl
  obtain ⟨_,snd,allow⟩ := slot_parts top xs ys F
  have init : layout bot = hAdd τ (columnShape ys) := by
    unfold bot
    rw [packed_initial_layout L V len sat front,snd,padded_short ys top.length U,pile_short ys U]
  obtain ⟨size,reg,_⟩ := actual_dummy_shape L V len sat waste budget pos
  refine ⟨τ,size,reg,Or.inr ⟨columnShape ys,layout last,?_,?_,?_⟩⟩
  · exact ⟨(columnShape_card _).trans M,columnShape_height ys 4 U,ys,rfl,M,U,P⟩
  · rw [←init]
    exact read_matrix bot (bitsOf V) ds (bits_bound V) (fun i => (bits_mass V i).trans (dem i))
  · have E : (fun j => last j+token r j) = targetReal z L :=
      loads_partition L V pos cap (fun j => allow _ (List.get_mem ..))
    have R := parity_strip last r
    rw [E,target] at R
    exact R

theorem wide_tableaux {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (width : 20 ≤ μ.rowLen 0)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) : Route μ (armRadius n) := by
  obtain B|D := wide_index hn hm t width H N
  · have E := index_decomposition hn
    rw [hm] at E
    have size : μ.card = n := by simpa using (Fintype.card_congr t).symm
    exact marked_route (size.trans E) B
  · exact direct_route D

#print axioms wide_tableaux
end
end KiwiLean.S0047.TenWide
