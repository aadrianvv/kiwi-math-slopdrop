import KiwiLean.R404.Dec24GPSObservedMeanSquare
import KiwiLean.R404.Dec24GPSUniformMixingKernel
import KiwiLean.R404.Dec24GPSActualProbeDistance
import KiwiLean.R404.Dec24GPSLatticeMSERate

/-! Actual mesoscopic approximation in mean square. All particles and
all coarse blocks are read from the same critical configuration. The
constant in the short-range term and the far-range kernel are uniform
in the aperture, observation mesh, all sites and the chosen board. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross KiwiLean.R404.Triangular.AreaAmplitude
open scoped ENNReal Topology BigOperators Classical

theorem actual_wired_area_mse {d σ : ℝ} (dp : 0<d)
    (sharp : Tendsto (fun r : ℝ=>r^armExponent*diskProb r) atTop (𝓝 d))
    (gps : Tendsto (fun r : ℝ=>r^armExponent*gpsAreaBox r) atTop (𝓝 σ)) :
    ∃ c A C : ℝ, 0<c ∧ c≤1 ∧ 0<A ∧ 0<C ∧ ∀ ε : ℝ, 0<ε → ∃ k : ℕ, (1-c)^k≤1/2 ∧
     ∀ {o : ℂ} {B R δ T ℓ : ℝ} {S L : ℕ} (W : Finset Site)
       (P : Site→AreaProbe c (gpsCenterDisk o (B+2))) (f : Site→ℝ),
       4≤B → 0<R → 0≤δ → 0≤T → 4*(L:ℝ)≤B → (L:ℝ)+1≤δ*R → (S:ℝ)+1≤T*R →
       (∀x∈W, (P x).site=x) → (∀x∈W, (P x).scale=ℓ) →
       (∀x∈W, dist (center x) o≤B/4) →
       (∀x∈W, (P x).m=k ∧ (P x).j=k ∧
          2*(102*ℓ+2*((((P x).b*1024^k)*4^k):ℕ))≤(L:ℝ)) →
       (∀x∈W,∀y∈W,latticeDist x y≤S) → (∀x∈W,0≤f x) → (∀x∈W,f x≤1) →
       (R^(-volumeExponent))^2*(∫w,(∑x∈W,f x*(P x).resid w)^2 ∂(siteLaw critical)) ≤
         (W.card:ℝ)/R^2*8*(A*δ^(2-2*armExponent)+(ε*C)*T^(2-2*armExponent)) := by
  obtain ⟨K,K0,arms⟩:=critical_axial_majorant_from_gps gps
  obtain ⟨c,C,cp,c1,Cpos,F⟩:=uniform_centered_pair_small dp sharp
  obtain ⟨p,hp⟩:=actual_area_rsw
  obtain ⟨M,mp,env⟩:=global_coarse_pair_kernel (c:=c) hp.attachment dp sharp
  refine ⟨c,armPairConstant K+M,C,cp,c1,add_pos (armPairConstant_pos _) mp,Cpos,?_⟩
  intro ε ep
  obtain ⟨k,cheap,small⟩:=F ε ep
  refine ⟨k,cheap,?_⟩
  intro o B R δ T ℓ S L W P f bp rp δ0 T0 diam cut width ref sc central room distS fnn fone
  have sp (x) (hx:x∈W):dist (center (P x).site) o≤B/4:=by rw [ref x hx];exact central x hx
  have sp' (x) (hx:x∈W):dist (center (P x).site) o≤(B+2)/4:=(sp x hx).trans (by linarith)
  have near (x) (hx:x∈W) (y) (hy:y∈W) (h : latticeDist x y≤L) :
      (P x).kernel (P y)≤(armPairConstant K+M)*(1+(latticeDist x y:ℝ))^(-(2*armExponent)):=by
    have X:=ref x hx
    have Y:=ref y hy
    have h' : latticeDist (P x).site (P y).site≤L:=by rwa [X,Y]
    have fine:=actual_wired_particle_pair bp (P x) (P y) (sp x hx) (sp y hy) diam h' K0 arms
    have H:=env (P x) (P y) (sp' x hx) (sp' y hy) ((sc y hy).trans (sc x hx).symm)
    have product:=mul_le_mul (P x).weight_le (P y).weight_le
      (show 0≤(P y).weight from measureReal_nonneg) (show 0≤(P x).arm from measureReal_nonneg)
    have price:=(mul_le_mul_of_nonneg_right product (show 0≤(siteLaw critical).real
      ((P x).boxHit∩(P y).boxHit) from measureReal_nonneg)).trans H
    rw [add_mul]
    exact ((P x).near_kernel_upper (P y)).trans (by simpa only [X,Y] using add_le_add fine price)
  have apart (x) (hx:x∈W) (y) (hy:y∈W) (h : L<latticeDist x y) : (P x).Away (P y).block:=by
    obtain ⟨mx,jx,bd⟩:=room x hx
    apply away_by_particle_distance
    rw [mx,jx,sc x hx,sc y hy,ref x hx,ref y hy]
    have D : (L:ℝ)<(latticeDist x y:ℝ):=by exact_mod_cast h
    linarith only [bd,D]
  have far (x) (hx:x∈W) (y) (hy:y∈W) (h:L<latticeDist x y) :
      (P x).kernel (P y)≤(ε*C)*(1+(latticeDist x y:ℝ))^(-(2*armExponent)):=by
    obtain ⟨mx,jx,_⟩:=room x hx
    obtain ⟨my,jy,_⟩:=room y hy
    have b:=small (P x) (P y) (sp' x hx) (sp' y hy) ((sc y hy).trans (sc x hx).symm)
      mx jx my jy (apart x hx y hy h) (apart y hy x hx (by rwa [latticeDist_comm]))
    rw [AreaProbe.residual_product_mean,ref x hx,ref y hy] at b
    exact (le_abs_self _).trans b
  rw [observed_mse_exact]
  exact normalized_lattice_small_kernel_sum W (fun x y=>(P x).kernel (P y)) f fnn fone
    (add_nonneg (armPairConstant_pos _).le mp.le) (mul_nonneg ep.le Cpos.le) rp δ0 T0 cut width distS near far

#print axioms actual_wired_area_mse
end KiwiLean.R404.GPSOccupation
end
