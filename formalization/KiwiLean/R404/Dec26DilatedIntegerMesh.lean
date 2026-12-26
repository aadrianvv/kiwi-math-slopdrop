import KiwiLean.R404.Dec26IntegerOpenPorts
import KiwiLean.R404.Dec26RegularDilationPorts

/-! The integer-mesh query at k=floor(s*n) is placed back on the
*common* field at mesh 1/(n+1). Both its location and thickness transform
exactly by the same (k+1)/(n+1), also for a negative lattice coordinate.
A different translation is allowed ONLY for a one-query marginal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter KiwiLean.R404.GPSRoom
open scoped Topology

def subMesh (s:ℝ)(n:ℕ):ℕ:=⌊s*(n:ℝ)⌋₊
def rawRate (s:ℝ)(n:ℕ):ℝ:=mesh (subMesh s n)/mesh n
theorem rawRate_pos (s:ℝ)(n:ℕ):0<rawRate s n:=div_pos (mesh_pos _) (mesh_pos _)

theorem rawRate_limit {s:ℝ}(sp:0≤s)(one:s≤1):Tendsto (rawRate s) atTop (𝓝 s):=by
  apply (tendsto_iff_dist_tendsto_zero).mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ (scaled_constant mesh mesh_inf 1)
  intro n
  have pm:=mesh_pos n
  have a:=Nat.floor_le (mul_nonneg sp (Nat.cast_nonneg n))
  have b:=Nat.lt_floor_add_one (s*(n:ℝ))
  have h:mesh n=(n:ℝ)+1:=by simp [mesh]
  have k:mesh (subMesh s n)=(⌊s*(n:ℝ)⌋₊:ℝ)+1:=by simp [mesh,subMesh]
  have eq:mesh (subMesh s n)/mesh n - s = (mesh (subMesh s n)-s*mesh n)/mesh n:=by field_simp
  rw [Real.dist_eq,rawRate,eq,abs_div,abs_of_pos pm,div_le_div_iff_of_pos_right pm,abs_le,k,h]
  constructor <;> nlinarith only [sp,one,a,b]

def roundedOrigin (R:ℝ)(c:ℝ×ℝ):Site:=(⌊R*c.1⌋,⌊R*c.2⌋)
theorem rounded_axis_limit (c:ℝ):Tendsto (fun n=>(⌊mesh n*c⌋:ℤ)/mesh n) atTop (𝓝 c):=by
  apply (tendsto_iff_dist_tendsto_zero).mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ (scaled_constant mesh mesh_inf 1)
  intro n
  rw [Real.dist_eq,abs_of_nonpos]
  · rw [neg_sub,sub_le_iff_le_add,←add_div]
    exact (le_div_iff₀ (mesh_pos n)).mpr (by nlinarith only [Int.lt_floor_add_one (mesh n*c)])
  apply sub_nonpos.mpr
  exact (div_le_iff₀ (mesh_pos n)).mpr (by nlinarith only [Int.floor_le (mesh n*c)])

theorem scaled_axis_port {N H:ℝ}(Npos:0<N)(Hpos:0<H)(c l u x d:ℝ):
    x/H∈Ioo (l-d) (u+d) ↔ x/N∈ scalarPort (H/N*c) (l-c) (u-c) (H/N) (H/N*d):=by
  change _ ∧ _ ↔ _ ∧ _
  rw [lt_div_iff₀ Hpos,div_lt_iff₀ Hpos,lt_div_iff₀ Npos,div_lt_iff₀ Npos]
  have A:((H/N*c+H/N*(l-c)-H/N*d)*N)=(l-d)*H:=by field_simp [Npos.ne'];ring
  have B:((H/N*c+H/N*(u-c)+H/N*d)*N)=(u+d)*H:=by field_simp [Npos.ne'];ring
  rw [A,B]

theorem actual_dilated_port {P:Rect}{d:ℝ}(dp:0<d)(s:ℝ)(n:ℕ)(c:ℝ×ℝ)(z:Site):
    z∈openPort P (subMesh s n) d ↔
      axialAt (mesh n) z∈
        scalarPort (rawRate s n*c.1) ((lo P).1-c.1) ((hi P).1-c.1) (rawRate s n) (rawRate s n*d)
        ×ˢ scalarPort (rawRate s n*c.2) ((lo P).2-c.2) ((hi P).2-c.2) (rawRate s n) (rawRate s n*d):=by
  rw [mem_openPort dp]
  exact and_congr (scaled_axis_port (mesh_pos n) (mesh_pos _) c.1 _ _ _ d)
    (scaled_axis_port (mesh_pos n) (mesh_pos _) c.2 _ _ _ d)

#print axioms rawRate_limit
#print axioms actual_dilated_port
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

