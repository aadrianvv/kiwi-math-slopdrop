import KiwiLean.R404.Dec24ShapeLiteralGyration
/-! Pairwise squared-distance gyration equals the usual squared deviation
from the actual finite sample's physical barycenter. This identity is in
the true Euclidean norm of the equilateral drawing, not the axial norm. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory Finset
open scoped ENNReal NNReal BigOperators Classical InnerProductSpace
variable {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem finite_pair_variance (C:Finset ι)(f:ι→E){n:ℕ}(hn:0<n)(hc:C.card=n):
    let B:=(n:ℝ)⁻¹ • ∑i∈C,f i
    (n:ℝ)⁻¹*(∑i∈C,(n:ℝ)⁻¹*∑j∈C,dist (f i) (f j)^2)/2=
      (n:ℝ)⁻¹*∑i∈C,dist (f i) B^2:=by
  intro B
  let av (g:ι→ℝ):=(n:ℝ)⁻¹*∑i∈C,g i
  have nz:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have ac (c:ℝ):av (fun _=>c)=c:=by
    simp only [av,Finset.sum_const,nsmul_eq_mul,hc,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have aa (g h:ι→ℝ):av (fun i=>g i+h i)=av g+av h:=by simp only [av,Finset.sum_add_distrib,mul_add]
  have ad (g h:ι→ℝ):av (fun i=>g i-h i)=av g-av h:=by simp only [av,Finset.sum_sub_distrib,mul_sub]
  have am (c:ℝ)(g:ι→ℝ):av (fun i=>c*g i)=c*av g:=by
    simp only [av,←Finset.mul_sum];ring
  have innerL (z:E):av (fun i=>⟪f i,z⟫_ℝ)=⟪B,z⟫_ℝ:=by
    simp only [av,B,real_inner_smul_left,←sum_inner]
  have innerR (z:E):av (fun i=>⟪z,f i⟫_ℝ)=⟪z,B⟫_ℝ:=by
    simp only [av,B,real_inner_smul_right,←inner_sum]
  let S:=av (fun i=>‖f i‖^2)
  have shell (z:E):av (fun i=>dist (f i) z^2)=S-2*⟪B,z⟫_ℝ+‖z‖^2:=by
    simp_rw [dist_eq_norm,norm_sub_sq_real]
    rw [aa,ad,ac,am,innerL]
  have shell' (i:ι):av (fun j=>dist (f i) (f j)^2)=S-2*⟪B,f i⟫_ℝ+‖f i‖^2:=by
    convert shell (f i) using 1
    exact congrArg av (funext fun j=>by rw [dist_comm (f i)])
  change av (fun i=>av (fun j=>dist (f i) (f j)^2))/2=av (fun i=>dist (f i) B^2)
  simp_rw [shell']
  rw [aa,ad,ac,am,innerR,shell B,real_inner_self_eq_norm_sq]
  change (S-2*‖B‖^2+S)/2=S-2*‖B‖^2+‖B‖^2
  ring
theorem finiteShapeSites_card {n:ℕ}{ω:Config}(h:clusterVolume ω=(n:ℕ∞)):(finiteShapeSites ω).card=n:=by
  have hf:(originCluster ω).Finite:=Set.encard_ne_top_iff.mp
    (show clusterVolume ω≠⊤ from h.symm ▸ ENat.natCast_ne_top n)
  rw [finiteShapeSites,dite_eq_left hf,←Set.ncard_eq_toFinset_card (originCluster ω) hf]
  change (clusterVolume ω).toNat=n
  rw [h];simp
theorem empirical_gyration_centered_sites {n:ℕ}(hn:0<n){ω:Config}(h:clusterVolume ω=(n:ℕ∞)):
    let R:=shapeNaturalScale n
    let C:=finiteShapeSites ω
    let X:=fun s:Site=>R⁻¹ • equilateral s
    let B:=(n:ℝ)⁻¹ • ∑s∈C,X s
    (shapeGyration (exactShapeEmpirical R ω))^2=(n:ℝ)⁻¹*∑s∈C,dist (X s) B^2:=by
  intro R C X B
  rw [empirical_gyration_pair_sum hn h]
  exact finite_pair_variance C X hn (finiteShapeSites_card h)
#print axioms empirical_gyration_centered_sites
end KiwiLean.R404.Triangular.Shape
