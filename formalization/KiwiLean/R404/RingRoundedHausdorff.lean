import KiwiLean.R404.RingRoundedDigitalCircle
/-! Full symmetric Hausdorff error for the actual plane polygonal frontier,
not just a bound for boundary tile centers. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Metric
private theorem normalized_dir {z:ℂ}(nz:0<‖z‖):
    ‖(‖z‖⁻¹:ℝ) • z‖=1 ∧ ‖z‖ • ((‖z‖⁻¹:ℝ) • z)=z:=by
 rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne',smul_smul,mul_inv_cancel₀ nz.ne',one_smul]
 exact ⟨rfl,rfl⟩
private theorem radial_dist {u:ℂ}(h:‖u‖=1)(s t:ℝ):dist (s • u) (t • u)=|s-t|:=by
 rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,h,mul_one]
theorem true_polygonal_rim_hausdorff {r:ℝ}(big:2<r):
    hausdorffDist (actualRoundedRim r) (sphere (0:ℂ) r)≤2:=by
 have rp:0<r:=by linarith
 apply hausdorffDist_le_of_mem_dist (by norm_num)
 · intro z hz
   obtain ⟨lo,up⟩:=genuine_rounded_rim_band big hz
   have zp:0<‖z‖:=by linarith
   let u:ℂ:=(‖z‖⁻¹:ℝ) • z
   obtain ⟨un,zu⟩:=normalized_dir zp
   refine ⟨r • u,?_,?_⟩
   · simp only [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos rp,show ‖u‖=1 from un,mul_one]
   · calc
       _ = dist (‖z‖ • u) (r • u) :=congrArg (fun x:ℂ=>dist x (r • u)) zu.symm
       _ = |‖z‖-r|:=radial_dist un _ _
       _ ≤ 2:=abs_le.mpr ⟨by linarith, by linarith⟩
 · intro y hy
   have yn:‖y‖=r:=by simpa only [mem_sphere,dist_zero_right] using hy
   let u:ℂ:=(‖y‖⁻¹:ℝ) • y
   obtain ⟨un,yu⟩:=normalized_dir (yn ▸ rp:0<‖y‖)
   obtain ⟨t,_,hit,lo,up⟩:=every_ray_hits_rounded_rim big u un
   refine ⟨t • u,hit,?_⟩
   calc
     dist y (t • u) = dist (‖y‖ • u) (t • u) :=congrArg (fun x:ℂ=>dist x (t • u)) yu.symm
     _ = |‖y‖-t|:=radial_dist un _ _
     _ ≤ 2:=abs_le.mpr ⟨by linarith, by linarith⟩
#print axioms true_polygonal_rim_hausdorff
end KiwiLean.R404.Triangular.Clock
