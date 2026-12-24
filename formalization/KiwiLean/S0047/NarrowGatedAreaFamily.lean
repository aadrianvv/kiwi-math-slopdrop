import KiwiLean.S0047.NarrowScalarExcess
import KiwiLean.S0047.NarrowGeometricRouting
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical
/-- For this genuine infinite Young-diagram family the two capacity ranges are
THEOREMS, not premises. Only the stated shape restrictions are required. -/
theorem geometric_sparse_placement (μ:YoungDiagram) {m j:ℕ} (jp:2≤j) (fits:2*j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (hooks:j.choose 2≤m) (caps:∀c,residualHeight μ j c≤m-j-1)
    (few:(univ.filter (fun c=>j-1<residualHeight μ j c)).card≤j+1):
    ∃P:Fin (μ.colLen 0)→Finset (Fin j),∃Q:Fin (μ.colLen 0)→Finset (Fin (m-2*j)),
      (∀i:Fin j,(univ.filter (fun c=>i∈P c)).card=m-i.val) ∧
      (∀i:Fin (m-2*j),(univ.filter (fun c=>i∈Q c)).card=m-(j+i.val)) ∧
      (∀c,(P c).card≤j-1) ∧ (∀c,(P c).card+(Q c).card=residualHeight μ j c):=by
  have bal:=residual_area μ (by omega:j>0) width height
  let k:=m-j
  have scale:k+j=m:=by dsimp [k];omega
  have remain:=concat_demand m k j
  have tail:(∑i:Fin j,(m-(k+i.val)))=demandPrefix j j:=by apply sum_congr rfl;intro i _;omega
  rw [scale,tail,triangle_area j] at remain
  change demandPrefix m k+(j.choose 2+j)=demandPrefix m m at remain
  rw [degree] at bal
  have total:(∑c,residualHeight μ j c)=demandPrefix m k:=by omega
  let W:=univ.filter (fun c=>j-1<residualHeight μ j c)
  obtain ⟨one,two⟩:=sparse_high_columns (residualHeight μ j) W jp (by dsimp [k];omega) scale total hooks caps few
    (by intro i hi;change _∉univ.filter _ at hi;simpa using hi)
  apply actual_hook_routing μ jp fits degree width height
  · intro t _ lt;have S:=one t lt;have T:=prefix_closed (m:=m) (k:=t) (by omega);omega
  · intro t a b;have S:=two t a b;have T:=prefix_closed (m:=m) (k:=t+1) (by dsimp [k] at scale;omega);omega
#print axioms geometric_sparse_placement
end
end KiwiLean.S0047.NarrowGate
