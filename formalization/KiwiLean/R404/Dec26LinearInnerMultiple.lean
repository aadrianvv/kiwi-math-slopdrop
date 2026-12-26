import KiwiLean.R404.Dec26NestedIntegerBracket
/-! Honest common modulus for a linearly growing lattice perturbation.
The scale-denominator A and all source fees are fixed before the input
rectangle, both terminal choices and the number of displaced layers. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
noncomputable section

theorem affordable_inner_multiple (A B N C:ℕ)(ap:0<A):
    ∃L:ℕ,0<L ∧ ∀n e:ℕ,(e+1)*L≤n→∃q a:ℕ,
     n=A*q+a ∧ 2*e≤a ∧ a<2*e+A ∧ N≤q ∧ 2*e+A≤q ∧
     (2*e+(2*e+A)*(2*B))*C≤q:=by
  let slope:=A*(2+(2+4*B)*C)+2
  let base:=A*(N+A+(A*(2*B))*C+1)+A
  refine ⟨slope+base,by dsimp only [slope];omega,?_⟩
  intro n e big
  let W:=2*e+(2*e+A)*(2*B)
  let upper:=2*e+A
  let need:=N+upper+W*C+1
  have enough:A*need+upper≤n:=by
    calc A*need+upper=e*slope+base:=by dsimp only [need,upper,W,slope,base];ring
         _≤(e+1)*(slope+base):=by
           nlinarith only [Nat.zero_le (e*base),Nat.zero_le slope]
         _≤n:=big
  have en:2*e≤n:=by dsimp only [upper] at enough;omega
  obtain ⟨q,a,eq,lo,hi⟩:=located_multiple A e n ap en
  have paid:need≤q:=by
    by_contra! less
    have le:=Nat.mul_le_mul_left A less.le
    change a<upper at hi
    omega
  refine ⟨q,a,eq,lo,hi,?_,?_,?_⟩ <;> dsimp only [need,upper,W] at paid <;> omega
#print axioms affordable_inner_multiple
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

