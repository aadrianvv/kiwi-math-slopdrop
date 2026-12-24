import KiwiLean.R412.SearchStaticBareSource
/-! All labelled connected unweighted finite graphs, not just graphs already supplied with an unspecified encodability witness, are legal square-tape inputs. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {n:ℕ}
def squareBytes (n:ℕ) (g:Fin n→Fin n→Bool) : List Bool :=
  List.ofFn fun i:Fin (n^2)=>if hn:0<n then
    g ⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [pow_two] using i.isLt)⟩ ⟨i.val%n,Nat.mod_lt _ hn⟩
  else false
theorem squareBytes_length (g:Fin n→Fin n→Bool):(squareBytes n g).length=n^2 := List.length_ofFn
theorem squareBytes_read (g:Fin n→Fin n→Bool) (x y:Fin n):flatAdj (squareBytes n g) x y=g x y := by
  let i:Fin (n^2):=⟨x.val*n+y.val,flat_address_lt x y⟩
  have hn:0<n:=Nat.zero_lt_of_lt x.isLt
  have row:i.val/n=x.val:=by
    change (x.val*n+y.val)/n=x.val
    rw [Nat.mul_comm x.val n,Nat.mul_add_div hn,Nat.div_eq_of_lt y.isLt,Nat.add_zero]
  have col:i.val%n=y.val:=by
    change (x.val*n+y.val)%n=y.val
    rw [Nat.mul_comm x.val n,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
  have fit:x.val*n+y.val<(squareBytes n g).length:=by rw [squareBytes_length];exact i.isLt
  unfold flatAdj
  rw [List.getElem?_eq_getElem fit]
  change (squareBytes n g)[i.val]'(by rw [squareBytes_length];exact i.isLt)=g x y
  simp only [squareBytes,List.getElem_ofFn,dite_eq_left hn]
  exact congrArg₂ g (Fin.ext row) (Fin.ext col)
theorem every_labelled_graph (G:SimpleGraph (Fin n)) :
    ∃bits:List Bool,bits.length=n^2 ∧ Represents (flatAdj bits) G ∧ ∃L:SourceLaws n bits,sourceGraph n bits L=G := by
  classical
  let f:=fun x y:Fin n=>decide (G.Adj x y)
  let bits:=squareBytes n f
  have rep:Represents (flatAdj bits) G:=by
    intro x y;rw [show flatAdj bits x y=f x y from squareBytes_read f x y];exact decide_eq_true_iff
  exact ⟨bits,squareBytes_length f,rep,SourceLaws.of_graph bits G rep,source_unique bits _ G rep⟩
theorem every_finite_presentation {X:Type} (G:SimpleGraph X) (e:X≃Fin n) :
    ∃bits:List Bool,bits.length=n^2 ∧ ∀x y,flatAdj bits (e x) (e y)=true ↔ G.Adj x y := by
  classical
  let f:=fun i j:Fin n=>decide (G.Adj (e.symm i) (e.symm j))
  refine ⟨squareBytes n f,squareBytes_length f,?_⟩
  intro x y;rw [squareBytes_read];simp only [f,Equiv.symm_apply_apply,decide_eq_true_eq]
#print axioms every_labelled_graph
#print axioms every_finite_presentation
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
