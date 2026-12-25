import KiwiLean.S0047.FiniteEightCoreSeed
import KiwiLean.S0047.FiniteSixCoreActual
import KiwiLean.S0047.FiniteEvenCoreTable
/-! At the exact prescribed finite source, every two-row target with second row
at least three occurs in both actual flip sectors, for every degree 15–64.
Only the degree-six and degree-eight central seed multiplicities are used. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem even_two_row_actual (a:Fin 6) (j:ℕ) (lo:3≤j) (hi:2*j≤(evenIndex a).val+10):
    Both (finiteSource (evenIndex a)) (twoRow ((evenIndex a).val+10) j):=by
  have J:j<14:=by have M:=a.isLt;change 2*j≤6+2*a.val+10 at hi;omega
  obtain ⟨turn,perm,C,D,sz⟩:=six_even_layouts a
  obtain ⟨I,fi,fc,fd,endIndex⟩:=six_even_fits a ⟨j,J⟩ lo hi
  have seed:Both (rowsShape (coreRows a)) (twoRow (coreRows a).sum (baseIndex a j)):=by
    by_cases h:a.val=2
    · simp only [h,ite_true] at I
      simpa only [coreRows,h,ite_true,show ([4,2,1,1]:List ℕ).sum=8 by decide] using eight_both _ I
    · simp only [h,ite_false] at I
      simpa only [coreRows,h,ite_false,I,show ([3,2,1]:List ℕ).sum=6 by decide] using six_both
  have G:=two_packets seed fi turn perm C.1 C.2.1 C.2.2 D.1 D.2.1 D.2.2 fc fd
  have pos:∀i:Fin 55,∀k∈finiteSourceRows i,0<k:=by decide
  have E:(finiteSource (evenIndex a)).rowLens=finiteSourceRows (evenIndex a):=rowLens_ofRowLens_eq_self (pos _)
  rw [←E,rowsShape_rowLens,sz,endIndex] at G
  exact G

theorem finite_two_rows_from_fifteen (i:Fin 55) (low:15≤ i.val+10)
    (j:ℕ) (hj:3≤j) (H:2*j≤ i.val+10):
    Both (finiteSource i) (twoRow (i.val+10) j):=by
  by_cases h:sixIndex i
  · exact six_two_row_actual i h j hj H
  obtain ⟨a,rfl⟩:=six_cover i low h
  exact even_two_row_actual a j hj H
#print axioms finite_two_rows_from_fifteen
end
end KiwiLean.S0047.FiniteCore
