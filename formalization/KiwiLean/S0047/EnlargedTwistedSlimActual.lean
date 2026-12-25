import KiwiLean.S0047.EnlargedTwistedSlimComplete
import KiwiLean.S0047.EnlargedTwistedParameters
import KiwiLean.S0047.EnlargedEveryDense
import KiwiLean.S0047.EnlargedZeroActual
/-! All target widths two through five, without a shape, capacity, or
first-four-rows assumption, at the *same prescribed source tableau*. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem large_narrow_width_at_index (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have K:=sum_le_slot_bound 5 (μ.rowLens.take 4) fun x hx=>by
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_take hx)
    rw [YoungDiagram.get_rowLens] at h
    exact h ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans five)
  have length:=List.length_take_le 4 μ.rowLens
  have W:(μ.rowLens.take 4).sum≤2*parityIndex n+3:=by omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,_⟩:=literal_low_parameters hn hm μ V W
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows];simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have H:=both_of_narrow_rows μ (h₃::q::q₅::l) hm (by omega:0<armRadius n)
      R A two five rows rfl
    intro p
    exact (H p).2 _ (largeTableau n hn) V

theorem large_narrow_width (n:ℕ) (hn:275≤n)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n (by omega)) V p:=
  large_narrow_width_at_index n (by omega) (index_ge_twenty_two hn) μ V two five
#print axioms large_narrow_width
end
end KiwiLean.S0047
