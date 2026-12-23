import KiwiLean.R404.Dec23GPSHausdorffPorts

/-! A genuinely fixed polygonal hole after rounding. `mask` is the pullback
of one closed sup-norm square in macroscopic axial coordinates; only the
sampling map varies with mesh. Both integer protective radii and their
strict rounding errors are explicit, with no rational mesh restriction. -/
noncomputable section
open Real Set Function Filter Metric
open scoped Topology Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Grid

def address (η:ℝ) (x:ℝ×ℝ) : Site:=(⌊x.1/η⌋,⌊x.2/η⌋)
def center (η:ℝ) (j:Site) : ℝ×ℝ :=(η*(j.1:ℝ),η*(j.2:ℝ))
def mask (R η ρ:ℝ) (j:Site):Set Site:=axialMesh R ⁻¹' Metric.closedBall (center η j) ρ

theorem rounding {η:ℝ} (pos:0<η) (z:ℝ×ℝ):dist z (center η (address η z))≤η:=by
  have one (u:ℝ):|u-η*(⌊u/η⌋:ℝ)|≤η:=by
    have low:=(le_div_iff₀ pos).mp (Int.floor_le (u/η))
    have top:=(div_lt_iff₀ pos).mp (Int.lt_floor_add_one (u/η))
    rw [abs_of_nonneg (by linarith only [low]:0≤u-η*(⌊u/η⌋:ℝ))]
    linarith only [top]
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨one _,one _⟩

/-- All indices of a bounded frame belong to the same finite set at all
meshes. This is a geometric bound, not a random tightness hypothesis. -/
theorem finite_addresses {η B:ℝ} (pos:0<η):
    (address η '' Metric.closedBall (0:ℝ×ℝ) B).Finite:=by
  let L:ℤ:=⌊(-B)/η⌋;let U:ℤ:=⌊B/η⌋
  apply ((Set.finite_Icc L U).prod (Set.finite_Icc L U)).subset
  rintro _ ⟨z,h,rfl⟩
  have eq:dist z (0:ℝ×ℝ)=max |z.1| |z.2|:=by rw [Prod.dist_eq];simp
  have bounds:=max_le_iff.mp (eq ▸ (Metric.mem_closedBall.mp h))
  have lr (a:ℝ) (ha:|a|≤B): ⌊a/η⌋∈Set.Icc L U:=
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp ha).1 pos.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp ha).2 pos.le)⟩
  exact ⟨lr _ bounds.1,lr _ bounds.2⟩

theorem mask_sandwich {R η ρ:ℝ} (rp:0<R) (ep:0<η) (margin:η≤ρ) (i:Site):
    boxAround i ⌊(ρ-η)*R⌋₊⊆mask R η ρ (address η (axialMesh R i)) ∧
    mask R η ρ (address η (axialMesh R i))⊆boxAround i ⌊(ρ+η)*R⌋₊:=by
  let z:=axialMesh R i; let b:=center η (address η z)
  have near:dist z b≤η:=rounding ep z
  have d (k:Site):dist z (axialMesh R k)=(latticeDist i k:ℝ)/R:=dist_scaledCoordinates rp _ _
  constructor
  · intro k hk
    have a:(latticeDist i k:ℝ)≤(⌊(ρ-η)*R⌋₊:ℝ):=by exact_mod_cast (show latticeDist i k≤_ from hk)
    have D:dist z (axialMesh R k)≤ρ-η:=by rw [d];exact (div_le_iff₀ rp).mpr (a.trans (Nat.floor_le (mul_nonneg (sub_nonneg.mpr margin) rp.le)))
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle _ z _).trans (by rw [dist_comm (axialMesh R k) z];linarith only [near,D])
  · intro k hk
    have close:dist (axialMesh R k) b≤ρ:=Metric.mem_closedBall.mp hk
    have sep:dist z (axialMesh R k)≤ρ+η:=(dist_triangle _ b _).trans (by rw [dist_comm b (axialMesh R k)];linarith only [near,close])
    rw [d] at sep
    exact Nat.le_floor ((div_le_iff₀ rp).mp sep)

#print axioms finite_addresses
#print axioms mask_sandwich
end KiwiLean.R404.Triangular.GPSNetwork.Grid
