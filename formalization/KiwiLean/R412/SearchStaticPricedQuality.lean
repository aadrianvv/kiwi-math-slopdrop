import KiwiLean.R412.SearchStaticStoredQuality
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
private theorem splitThree (r c w b:ℕ) (H:r+c+w≤b) : r≤b ∧ c≤b ∧ w≤b := by omega
private theorem rawRaise {a:RawLine} {w W:ℕ} (H:a.Fits w) (hb:w≤W) : a.Fits W :=
  ⟨H.1.trans hb,fun b hb'=>(H.2 b hb').trans hb⟩
theorem PriceCase.stored_word_budget (h k:ℕ):∃L:ℕ,∀a:PriceCase h k,
    a.charge.1.length≤(a.n+2)^L ∧ ∀t∈a.charge.1,t.cells.length≤(a.n+2)^L ∧ t.Fits ((a.n+2)^L) ∧ positiveLine t := by
  have C:PriceCase.Grow (fun a:PriceCase h k=>a.w.numCols):=PriceCase.growNames.1.mono fun a=>a.col.sized.ge.trans (Nat.le_add_right ..)
  have R:PriceCase.Grow (fun a:PriceCase h k=>a.visits.seq.1.length):=PriceCase.growNames.2.mono fun _=>Nat.le_add_right ..
  have W:=@PriceCase.growWidth h k
  obtain ⟨L,Q⟩:=((R.add C).add ((VisitGrowth.const 1).add ((VisitGrowth.const 8).mul W)))
  refine ⟨L,fun a=>?_⟩
  have B:=splitThree a.visits.seq.1.length a.w.numCols (1+8*a.wireBound) ((a.n+2)^L) (Q a)
  have K:=a.storedQuality
  refine ⟨K.1.le.trans B.1,fun t ht=>?_⟩
  have Z:=K.2 t ht
  exact ⟨Z.1.le.trans B.2.1,rawRaise Z.2.1 B.2.2,Z.2.2⟩
#print axioms PriceCase.stored_word_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
