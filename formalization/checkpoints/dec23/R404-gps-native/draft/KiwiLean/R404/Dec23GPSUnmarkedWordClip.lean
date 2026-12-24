import KiwiLean.R404.Dec23GPSActivatedClocks
import KiwiLean.R404.Dec23NolinRelaxedBoundary
import KiwiLean.R404.Dec23PhysicalArmWindows

/-! Crop either extremity of an arbitrary true polychromatic lattice
word. Constants depend only on the physical mask padding, microscopic
start and exponent, not the inner or outer test radius. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks PolyClip

def criticalWords (j s t:ℕ):Set Config:={w|∃σ:Nolin.MixedWord j,w∈Nolin.relaxedEvent σ s t}

theorem clipped_disk_cost {D:ℝ→Set Site} {B θ M:ℝ} {N s t j:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (start:1≤N) (θ0:0≤θ) (M0:0≤M)
    (s1:1≤s) (st:s<t)
    (power:∀v:ℝ,2*(padding B*((2*N*s:ℕ):ℝ))≤v→
      PhysicalArm.weight D half j (padding B*((2*N*s:ℕ):ℝ)) v≤M*((padding B*((2*N*s:ℕ):ℝ))/v)^θ):
    (siteLaw half).real (criticalWords j s t)≤max 1 M*(2*(4*(N:ℝ)*padding B)^2)^θ*((s:ℝ)/(t:ℝ))^θ:=by
  let k:=padding B
  let L:=4*(N:ℝ)*k
  have k8 : 8≤k:=padding_ge_eight disks.error_nonneg
  have kp : 0<k := by linarith only [k8]
  have N1 : 1≤(N:ℝ) := by exact_mod_cast start
  have L1 : 1≤L := by dsimp [L];nlinarith only [mul_le_mul N1 k8 (by norm_num) (by linarith only [N1])]
  have sz : (1:ℝ)≤s := by exact_mod_cast s1
  have sp : 0<(s:ℝ) := zero_lt_one.trans_le sz
  have tp : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  change (siteLaw half).real (criticalWords j s t) ≤ max 1 M*(2*L^2)^θ*((s:ℝ)/(t:ℝ))^θ
  apply six_cost L1 θ0 sp tp measureReal_le_one
  intro large
  let S:=2*N*s
  have sub : s+1≤S := by dsimp [S];nlinarith only [Nat.mul_le_mul_right s start,s1]
  have Sval : (S:ℝ)=2*N*s := by dsimp [S];push_cast;rfl
  have J : ((t-1:ℕ):ℝ)=(t:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
  have scale : 2*k^2*(S:ℝ)≤((t-1:ℕ):ℝ) := by
    rw [J,Sval];dsimp [L] at large
    have HN:=mul_nonneg (sub_nonneg.mpr N1) (show 0≤(N:ℝ)*k^2*s by positivity)
    have HS:=mul_le_mul (show 1≤(N:ℝ)*k^2 by nlinarith only [mul_le_mul N1 (show 1≤k^2 by nlinarith only [k8,sq_nonneg (k-1)]) (by norm_num) (by linarith only [N1])]) sz (by norm_num) (by positivity)
    nlinarith only [large,HN,HS]
  have sep : 2*(k*(S:ℝ))≤((t-1:ℕ):ℝ)/k := (le_div_iff₀ kp).mpr (by nlinarith only [scale])
  have incl : criticalWords j s t⊆PhysicalArm.event D j (k*(S:ℝ)) (((t-1:ℕ):ℝ)/k) :=
    fun w ⟨σ,hit⟩=>Nolin.relaxed_to_disk disks σ sub scale hit
  apply (measureReal_mono (μ:=siteLaw half) incl).trans ((power _ sep).trans ?_)
  apply mul_le_mul_of_nonneg_left _ M0
  apply Real.rpow_le_rpow (by positivity) _ θ0
  have Lp : 0<L := zero_lt_one.trans_le L1
  have h2 : (2:ℝ)≤t := by exact_mod_cast (show 2≤t by omega)
  have rr : 2*k≤L := by dsimp [L];nlinarith only [mul_le_mul_of_nonneg_right N1 kp.le,kp.le]
  apply div_le_div₀ (by positivity) _ (div_pos tp Lp) _
  · rw [Sval];dsimp [L];nlinarith only [mul_nonneg (show 0≤(N:ℝ)*k by positivity) sp.le]
  · rw [J,div_le_div_iff₀ Lp kp]
    nlinarith only [mul_le_mul_of_nonneg_right rr (show 0≤(t:ℝ)-1 by linarith),mul_le_mul_of_nonneg_right h2 kp.le]


#print axioms clipped_disk_cost
end KiwiLean.R404.Triangular.GPSLocal
