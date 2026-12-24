import KiwiLean.S0047.NarrowStaircaseRouting
import KiwiLean.S0047.NarrowLeadingCapacity

/-! The exact finite-matrix certificate for an ACTUAL skew Young shape
whose removed hook is (j,1^binom(j,2)). The total number of slots is
proved from the triangular degree of the input shape. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem actual_hook_routing (μ:YoungDiagram) {m j:ℕ} (jp:2≤j) (fits:2*j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (short:∀t:ℕ,0<t→t<j-1→t*m-t.choose 2≤∑c,min (residualHeight μ j c) t)
    (full:∀t:ℕ,j-1≤t→t≤m-j-1→(t+1)*m-(t+1).choose 2≤∑c,min (residualHeight μ j c) t):
    ∃P:Fin (μ.colLen 0)→Finset (Fin j),∃Q:Fin (μ.colLen 0)→Finset (Fin (m-2*j)),
      (∀i:Fin j,(univ.filter (fun c=>i∈P c)).card=m-i.val) ∧
      (∀i:Fin (m-2*j),(univ.filter (fun c=>i∈Q c)).card=m-(j+i.val)) ∧
      (∀c,(P c).card≤j-1) ∧ (∀c,(P c).card+(Q c).card=residualHeight μ j c):=by
  let k:=m-2*j
  have mk:j+k+j=m:=by dsimp [k];omega
  have remain:=concat_demand m (j+k) j
  have tail:(∑i:Fin j,(m-((j+k)+i.val)))=demandPrefix j j:=by
    apply sum_congr rfl;intro i _;omega
  rw [mk,tail,triangle_area j] at remain
  change demandPrefix m (j+k)+(j.choose 2+j)=demandPrefix m m at remain
  have bal:=residual_area μ (by omega:j>0) width height
  rw [degree] at bal
  have R:demandPrefix m (j+k)=∑c,residualHeight μ j c:=by omega
  apply staircase_routing jp (residualHeight μ j)
  · rw [concat_demand];exact R
  · intro t h e;have A:=prefix_closed (m:=m) (k:=t) (by omega)
    exact (by omega:demandPrefix m t=t*m-t.choose 2) ▸ short t h e
  · intro t h e;have A:=prefix_closed (m:=m) (k:=t+1) (by dsimp [k] at mk;omega)
    have E:=full t h (by dsimp [k] at mk;omega)
    omega

#print axioms actual_hook_routing
end
end KiwiLean.S0047.NarrowGate
