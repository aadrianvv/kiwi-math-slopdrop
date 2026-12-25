import KiwiLean.S0047.EnlargedTwelveHighTiles

/-! The two marked branches give literal placements of both the whole
band and the even columns. The complementary shape has exactly 55
cells, satisfies the cyclic regularity test at ten, and has an actual
Littlewood–Richardson tableau into the original target. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram

def Placed (xs : List ℕ) (μ : YoungDiagram) : Prop :=
  ∃ e : Columns.Cells xs ≃ μ.cells, (∀ c, (e c).val.1 = Columns.row c) ∧
    (∀ c c', (e c).val.2 = (e c').val.2 ↔ Columns.col c = Columns.col c')

def MarkedLayout (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (ps : List (ℕ × ℕ)) (τ s e : YoungDiagram),
    d ≤ 4 ∧ (ps.map Prod.fst).sum = 23 ∧ (ps.map Prod.snd).sum = 2*r ∧
    (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d)) ∧ Clearance ps ∧
    Placed (ps.map (fun p => p.1+p.2)) s ∧ Placed (ps.map Prod.snd) e ∧
    s.card = 23+2*r ∧ e.card = 2*r ∧ (∀ i, Even (e.colLen i)) ∧ e.rowLen 0 ≤ 8 ∧
    τ.card = (staircase 10).card ∧ Cut.RegularCyclicShape 10 τ ∧
    Nonempty (TauCeti.LRTableau τ μ s)

theorem marked_layout {μ : YoungDiagram} {r : ℕ} (size : μ.card = 78+2*r) (T : Tiles μ r) :
    MarkedLayout μ r := by
  obtain ⟨d,ps,x,y,l,lo,du,base,extra,total,good,count,A,order,fit,sub⟩ := T
  obtain ⟨X,Y,xs,orig,inc⟩ := prefix_lift_reserved μ order fit
  let s := columnShape (ps.map (fun p => p.1+p.2))
  let e := columnShape (ps.map Prod.snd)
  have ss : s.card = 23+2*r := (columnShape_card _).trans total
  have ee : e.card = 2*r := (columnShape_card _).trans extra
  obtain ⟨L,wt,out,reg⟩ := reserved_band_columns 10 X Y xs s ((sub_columns_sound sub).trans inc)
  have lr := ColumnLR.column_lr L
  rw [wt,out,←orig] at lr
  have mass := (Classical.choice lr).card_eq
  rw [size,ss] at mass
  refine ⟨d,ps,ColumnLR.inn L,s,e,du,base,extra,?_,A,
    columnShape_placement _,columnShape_placement _,ss,ee,?_,?_,?_,reg,lr⟩
  · intro p hp
    exact ⟨(good p hp).1,(good p hp).2.1,(good p hp).2.2.1⟩
  · apply even_colshape
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact (good p hp).2.2.2
  · simpa only [e,columnShape_rowLen] using count
  · rw [staircase_card];change _ = 55;omega

theorem high_placements {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    MarkedLayout μ (armRadius n) ∨ packedColumns μ (armRadius n) ∨ packedRows μ (armRadius n) := by
  obtain ⟨ru,area⟩ := twelve_dimensions hn hm t
  rw [hm] at high
  obtain T|D|W := high_layout ru area H N high
  · exact Or.inl (marked_layout area T)
  · exact Or.inr (Or.inl (pack_columns D))
  · exact Or.inr (Or.inr (pack_rows area W))

#print axioms marked_layout
#print axioms high_placements
end
end KiwiLean.S0047.TwelveResidual
