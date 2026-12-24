import KiwiLean.R007.PhysicalBoundaryProcess
import KiwiLean.R007.PhysicalRunningWitness
import KiwiLean.R007.MaximalEnvelope
/-! An all-prefix, all-even-moment coupling cost for the actual
unpermuted sequence of geometric letters against its Gaussian cells.
The price does not sum a boundary error once per cell: that would
lose the polynomial gain. Instead each completed prefix is charged
once per row and each inside error once per cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

set_option maxHeartbeats 400000 in
theorem simultaneous_prefix_price {m l:ℕ}(hm:0<m)(hl:0<l)
    (h:ℕ→ℝ) (hp:∀j,0<h j)(cap:∀i:Fin (m*l),h i.val≤1)
    (Q:Measure (Fin m→CellRow l))[IsProbabilityMeasure Q]
    (ind:iIndepFun (fun (g:Fin m) (z:Fin m→CellRow l)=>z g) Q)
    (raw:∀g:Fin m, MeasurePreserving (fun w:Fin m→CellRow l=>(w g).1.2) Q
         (blockLaw (fun i:Fin l=>expSuccess (h (rowOffset l g i)) (hp _))) ∧
       MeasurePreserving (fun w:Fin m→CellRow l=>(w g).2) Q
         (normalCells (fun i=>letterVariance (expSuccess (h (rowOffset l g i)) (hp _)) (h (rowOffset l g i))) l))
    (p:ℕ)(four:4≤p)(ev:Even p)(K A V B:ℝ)(K1:1≤K)(V0:0≤V)(B0:0≤B)
    (bound:(m:ℝ)≤A*K^48)
    (var:∀g:Fin m,(∫z,(rowResidual h hp g.val (z g))^2 ∂Q)≤V*K^46)
    (high:residualConst p*(sqrt (l:ℝ))^p≤B*K^(24*p)):
    let M:=fun z:Fin m→CellRow l=>runAbs (physicalCellError h hp z) (m*l)
    Integrable (fun z=>(M z)^p) Q ∧
      (∫z,(M z)^p ∂Q)≤2^p*((m:ℝ)*((K^47)^p*exp (2^p*A*(V+B)))+
          (m:ℝ)*((l:ℝ)+1)*(residualConst p*(sqrt (l:ℝ))^p)):=by
  intro M
  let D:=fun (g:Fin m) (z:Fin m→CellRow l)=>rowResidual h hp g.val (z g)
  let W:Fin m→Fin (l+1)→(Fin m→CellRow l)→ℝ:=fun (g:Fin m) (t:Fin (l+1)) (z:Fin m→CellRow l)=>coupledPrefix h hp g t.val (by omega) (z g)
  let S:=fun (g:Fin m) (z:Fin m→CellRow l)=>∑j:Fin g.val,D (j.castLE g.isLt.le) z
  let U:=((K^47)^p*exp (2^p*A*(V+B)))
  let Vloc:=residualConst p*(sqrt (l:ℝ))^p
  have Krow(g:Fin m)(i:ℕ)(hi:i∈range l):h (rowOffset l g i)≤1:=cap (finProdFinEquiv (g,⟨i,mem_range.mp hi⟩))
  have centerD (g:Fin m): (∫z,D g z ∂Q)=0:=(true_row_centered (Ω:=Fin m→CellRow l) (Q:=Q) h hp g.val l (fun (z:Fin m→CellRow l)=>z g) (raw g).1 (raw g).2).2
  have IW (g:Fin m)(u:Fin (l+1)): Integrable (fun z=>|W g u z|^p) Q ∧ (∫z,|W g u z|^p ∂Q)≤Vloc:=
    true_row_prefix_price (Ω:=Fin m→CellRow l) (Q:=Q) h hp g.val l p (Krow g) (by omega) ev (fun (z:Fin m→CellRow l)=>z g) (raw g).1 (raw g).2 u.val (by omega)
  have full(g:Fin m):W g ⟨l,Nat.lt_succ_self _⟩=D g:=by rfl
  have terminal(g:Fin m):Integrable (fun z=>|D g z|^p) Q ∧ (∫z,|D g z|^p ∂Q)≤Vloc:=by
    have H:=IW g ⟨l,Nat.lt_succ_self _⟩
    rw [full g] at H;exact H
  have DI(g:Fin m):Integrable (fun z=>|D g z|^p) Q:=(terminal g).1
  have DH(g:Fin m):(∫z,|D g z|^p ∂Q)≤B*K^(24*p):=(terminal g).2.trans high
  have ID:iIndepFun D Q:=ind.comp (fun g z=>rowResidual h hp g.val z) (fun g=>rowResidual_meas h hp g.val)
  have md(g:Fin m):Measurable (D g):=(rowResidual_meas h hp g.val).comp (measurable_pi_apply g)
  have IS(g:Fin m):Integrable (fun z=>|S g z|^p) Q ∧ (∫z,|S g z|^p ∂Q)≤U:=
    realised_boundary_price (Ω:=Fin m→CellRow l) (P:=Q) D md ID p four ev K A V B K1 V0 B0 centerD DI bound var DH g.val g.isLt.le
  have MF:Measurable M:=(runAbs_meas _).comp (Measurable.of_eval (physical_path_meas h hp))
  have witness(z:Fin m→CellRow l):∃g:Fin m,∃t:Fin (l+1),M z=|S g z+W g t z|:=extremal_prefix_split hm hl h hp z
  exact two_level_envelope Q m l p U Vloc M MF (fun z=>runAbs_nonneg _ _) S W witness IS IW
#print axioms simultaneous_prefix_price
end KiwiLean.R007.BlockFourier
