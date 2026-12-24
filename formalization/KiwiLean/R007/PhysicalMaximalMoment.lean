import KiwiLean.R007.PhysicalBoundaryProcess
import KiwiLean.R007.PhysicalCellPrefix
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

theorem physical_path_meas {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (i:ℕ):
    Measurable (fun z:Fin m→CellRow l=>physicalCellError h hp z i):=by
  by_cases e:i<m*l
  · have x:Measurable (fun z:Fin m→CellRow l=>(z (⟨i,e⟩:Fin (m*l)).divNat).1.2 (⟨i,e⟩:Fin (m*l)).modNat):=
      (measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
    have g:Measurable (fun z:Fin m→CellRow l=>(z (⟨i,e⟩:Fin (m*l)).divNat).2 (⟨i,e⟩:Fin (m*l)).modNat):=
      (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
    simpa only [physicalCellError,dite_eq_left e,originalPath,normalPath] using
      ((measurable_of_countable (fun n:ℕ=>h i*centeredGeo (expSuccess (h i) (hp i)) n)).comp x).sub g
  · simp only [physicalCellError,dite_eq_right e];exact measurable_const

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
  let W:=fun (g:Fin m) (t:Fin (l+1)) (z:Fin m→CellRow l)=>coupledPrefix h hp g t.val (by omega) (z g)
  let S:=fun (g:Fin m) (z:Fin m→CellRow l)=>∑j:Fin g.val,D (j.castLE g.isLt.le) z
  let U:=((K^47)^p*exp (2^p*A*(V+B)))
  let Vloc:=residualConst p*(sqrt (l:ℝ))^p
  have Krow(g:Fin m)(i:ℕ)(hi:i∈range l):h (rowOffset l g i)≤1:=cap (finProdFinEquiv (g,⟨i,mem_range.mp hi⟩))
  have C(g:Fin m): (∫z,D g z ∂Q)=0:=(true_row_centered h hp g l (fun z=>z g) (raw g).1 (raw g).2).2
  have IW (g:Fin m)(u:Fin (l+1)): Integrable (fun z=>|W g u z|^p) Q ∧ (∫z,|W g u z|^p ∂Q)≤Vloc:=
    true_row_prefix_price h hp g l p (Krow g) (by omega) ev _ (raw g).1 (raw g).2 u.val (by omega)
  have last(g:Fin m)(z:Fin m→CellRow l):W g ⟨l,Nat.lt_succ_self _⟩ z=D g z:=rfl
  have DI(g:Fin m):Integrable (fun z=>|D g z|^p) Q:=by
    simpa only [←last] using (IW g ⟨l,Nat.lt_succ_self _⟩).1
  have DH(g:Fin m):(∫z,|D g z|^p ∂Q)≤B*K^(24*p):=by
    have H: (∫z,|D g z|^p ∂Q)≤Vloc:=by simpa only [last] using (IW g ⟨l,Nat.lt_succ_self _⟩).2
    exact H.trans high
  have ID:iIndepFun D Q:=ind.comp (fun g z=>rowResidual h hp g.val z) (fun g=>rowResidual_meas h hp g.val)
  have md(g:Fin m):Measurable (D g):=(rowResidual_meas h hp g.val).comp (measurable_pi_apply g)
  have IS(g:Fin m):Integrable (fun z=>|S g z|^p) Q ∧ (∫z,|S g z|^p ∂Q)≤U:=
    realised_boundary_price D md ID p four ev K A V B K1 V0 B0 C DI bound var DH g.val g.isLt.le
  let E:=fun z:Fin m→CellRow l=>∑g:Fin m,|S g z|^p
  let F:=fun z:Fin m→CellRow l=>∑g:Fin m,∑u:Fin (l+1),|W g u z|^p
  have Fint(g:Fin m):Integrable (fun z=>∑u:Fin (l+1),|W g u z|^p) Q:=integrable_finsetSum _ (fun u _=>(IW g u).1)
  have IE:Integrable E Q:=integrable_finsetSum _ (fun g _=>(IS g).1)
  have IF:Integrable F Q:=integrable_finsetSum _ (fun g _=>Fint g)
  have EE:(∫z,E z ∂Q)≤(m:ℝ)*U:=by
    unfold E;rw [integral_finsetSum _ (fun g _=>(IS g).1)]
    calc _≤∑_g:Fin m,U:=sum_le_sum (fun g _=>(IS g).2)
         _=_:=by simp
  have FI(g:Fin m):(∫z,∑u:Fin (l+1),|W g u z|^p ∂Q)≤((l:ℝ)+1)*Vloc:=by
    rw [integral_finsetSum _ (fun u _=>(IW g u).1)]
    calc _≤∑_u:Fin (l+1),Vloc:=sum_le_sum (fun u _=>(IW g u).2)
         _=_:=by simp
  have FF:(∫z,F z ∂Q)≤(m:ℝ)*((l:ℝ)+1)*Vloc:=by
    unfold F;rw [integral_finsetSum _ (fun g _=>Fint g)]
    calc _≤∑_g:Fin m,((l:ℝ)+1)*Vloc:=sum_le_sum (fun g _=>FI g)
         _=_:=by simp [mul_assoc]
  have dom(z:Fin m→CellRow l):(M z)^p≤2^p*(E z+F z):=by
    obtain ⟨n,hn,e⟩:=runAbs_witness (physicalCellError h hp z) (m*l)
    obtain ⟨g,t,eq⟩:=prefix_position hm hl n hn
    have P:pref (physicalCellError h hp z) n=S g z+W g t z:=by rw [eq];exact physical_prefix_split h hp z g t.val (by omega)
    have ds:|S g z|^p≤E z:=single_le_sum (f:=fun a:Fin m=>|S a z|^p) (fun _ _=>by positivity) (mem_univ g)
    have dw:|W g t z|^p≤∑u:Fin (l+1),|W g u z|^p:=single_le_sum (f:=fun u:Fin (l+1)=>|W g u z|^p) (fun _ _=>by positivity) (mem_univ t)
    have dw':(∑u:Fin (l+1),|W g u z|^p)≤F z:=single_le_sum (f:=fun a:Fin m=>∑u:Fin (l+1),|W a u z|^p) (fun _ _=>sum_nonneg (fun _ _=>by positivity)) (mem_univ g)
    change (runAbs (physicalCellError h hp z) (m*l))^p≤_
    rw [e,P];exact (abs_add_upper _ _ p).trans (mul_le_mul_of_nonneg_left (add_le_add ds (dw.trans dw')) (by positivity))
  have mf:Measurable M:=(runAbs_meas _).comp (Measurable.of_eval (physical_path_meas h hp))
  have FJ:Integrable (fun z=>(2:ℝ)^p*(E z+F z)) Q:=(IE.add IF).const_mul _
  have IJ:Integrable (fun z=>(M z)^p) Q:=FJ.mono' (mf.pow_const _).aestronglyMeasurable
    (ae_of_all _ (fun z=>by rw [Real.norm_of_nonneg (pow_nonneg (runAbs_nonneg _ _) p)];exact dom z))
  refine ⟨IJ,(integral_mono IJ FJ dom).trans ?_⟩
  rw [integral_const_mul,integral_add IE IF]
  exact mul_le_mul_of_nonneg_left (add_le_add EE FF) (by positivity)
#print axioms simultaneous_prefix_price
end KiwiLean.R007.BlockFourier
