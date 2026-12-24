import KiwiLean.R404.Dec24GPSOffsetArmProfile
import KiwiLean.R404.Dec24GPSOffsetCoefficient
import KiwiLean.R404.Dec24GPSScaledCentre


/-! The limiting first-moment density of the actual wired particles
in a rounded off-centre disk. Both the macroscopic sampled site and
the disk center may move. No continuity of a chosen Riemann map
or of a proposed area measure is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem actual_wired_particle_density {a η:ℝ} (pη:0<η) (sup:UniformPrefactor a η)
    {r:ℕ→ℝ} (rp:∀j,0<r j) (grow:Tendsto r atTop atTop) (q z:ℕ→Site)
    {c:ℂ} (inside:‖c‖<1)
    (member:∀j,z j∈gpsCenterDisk (center (q j)) (r j))
    (position:Tendsto (fun j=>(r j)⁻¹ • (center (q j)-center (z j))) atTop (𝓝 c)) :
    Tendsto (fun j=>(r j)^armExponent*(siteLaw critical).real
      {w:Config | z j∈wired (gpsCenterDisk (center (q j)) (r j)) w}) atTop
      (𝓝 (a/(crad (ball c 1))^armExponent)) := by
  let v:=fun j=>q j-z j
  have E j : (fun s:Site=>z j+s) ⁻¹' gpsCenterDisk (center (q j)) (r j)=
      gpsCenterDisk (center (v j)) (r j):=by
    ext x
    change dist (center (z j+x)) (center (q j))≤_ ↔ dist (center x) (center (q j-z j))≤_
    rw [gps_center_distance,gps_center_distance,show z j+x-q j=x-(q j-z j) by abel]
  have sub j : center (v j)=center (q j)-center (z j):=by
    change asComplex (equilateral (q j-z j))=_
    have he:=equilateral_add (q j-z j) (z j)
    rw [sub_add_cancel] at he
    rw [show equilateral (q j-z j)=equilateral (q j)-equilateral (z j) from eq_sub_iff_add_eq.mpr he.symm]
    rfl
  have v0 j:0∈gpsCenterDisk (center (v j)) (r j):=by
    rw [←E j]
    change z j+0∈gpsCenterDisk _ _
    simpa only [add_zero] using member j
  have distlim:Tendsto (fun j=>dist c ((r j)⁻¹ • (center (q j)-center (z j)))) atTop (𝓝 0):=by
    simpa only [dist_self] using (tendsto_const_nhds (x:=c)).dist position
  have err:Tendsto (fun j=>dist ((r j:ℂ)*c) (center (v j))/r j) atTop (𝓝 0):=by
    apply distlim.congr
    intro j
    rw [←sub j]
    calc dist c ((r j)⁻¹ • center (v j))=
        dist ((r j)⁻¹ • ((r j) • c)) ((r j)⁻¹ • center (v j)):=by rw [smul_smul,inv_mul_cancel₀ (rp j).ne',one_smul]
       _ = _ := by
        rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp j)),Complex.real_smul,div_eq_inv_mul]
  have H:=offset_arm_profile pη sup inside r v rp grow v0 err
  apply H.congr
  intro j
  rw [anchored_wired_price (member j),E j]

#print axioms actual_wired_particle_density
end KiwiLean.R404.Triangular.RecordCross
end
