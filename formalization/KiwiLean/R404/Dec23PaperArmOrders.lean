import KiwiLean.R404.Dec23NolinCharacteristicWindow
/-! Raw asymptotic statements from DGLZ (1.6) and Lemma 2.6(3)
suffice, without assuming any finite-radius constants or nearcritical
disk comparison. Any strict six-arm exponent below 35/12 is available. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

structure PaperArmUpper (D:ℝ→Set Site) : Prop where
  fixed_four:∀u:ℝ,1≤u → ∃c:ℝ,∀ᶠ v:ℝ in atTop,
    PhysicalArm.weight D critical 4 u v * v^(5/4:ℝ)≤c
  ratio_six:∀ε:ℝ,0<ε → ∃d:ℝ,0<d ∧ ∀u v:ℝ,1≤u → u<v → u/v≤d →
    PhysicalArm.weight D critical 6 u v≤(u/v)^(35/12-ε)

theorem disk_powers_of_paper {D:ℝ→Set Site} {B:ℝ} (b0:0≤B)
    (raw:PaperArmUpper D) {β:ℝ} (bp:0<β) (b1:β<11/12) :
    ∃C₄ C₆:ℝ,DiskPowers D B C₄ C₆ β := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight b0
  have k1:1≤2*k:=by linarith
  obtain ⟨c,large⟩:=raw.fixed_four _ k1
  obtain ⟨V,H⟩:=eventually_atTop.1 large
  let e:=35/12-(2+β)
  have ep:0<e:=by dsimp only [e];linarith
  obtain ⟨d,dp,S⟩:=raw.ratio_six _ ep
  let c₆:=max 1 ((d^(2+β))⁻¹)
  have c1:1≤c₆:=le_max_left _ _
  refine ⟨max c ((max V 1)^(5/4:ℝ)),c₆,bp,?_,?_,zero_le_one.trans c1⟩
  · intro v kv
    by_cases ok:V≤v
    · exact (H _ ok).trans (le_max_left _ _)
    · have vp:0<v:=by change 2*k<v at kv;linarith
      exact ((mul_le_of_le_one_left (Real.rpow_nonneg vp.le _) (show PhysicalArm.weight D critical 4 (2*k) v≤1 from measureReal_le_one)).trans
        (Real.rpow_le_rpow vp.le ((lt_of_not_ge ok).le.trans (le_max_left _ _)) (by norm_num))).trans (le_max_right _ _)
  · intro u v u1 uv
    have up:0<u:=zero_lt_one.trans_le u1
    have vp:=up.trans uv
    have x0:0<u/v:=div_pos up vp
    have pow0:=Real.rpow_pos_of_pos x0 (2+β)
    by_cases small:u/v≤d
    · have F:=S u v u1 uv small
      rw [show 35/12-e=2+β by dsimp only [e];ring] at F
      exact F.trans (le_mul_of_one_le_left pow0.le c1)
    · have large:d≤u/v := (lt_of_not_ge small).le
      have P := Real.rpow_le_rpow dp.le large (by linarith : 0≤2+β)
      have dd:=Real.rpow_pos_of_pos dp (2+β)
      apply (show PhysicalArm.weight D critical 6 u v≤1 from measureReal_le_one).trans
      calc (1:ℝ) = (d^(2+β))⁻¹ * d^(2+β) := (inv_mul_cancel₀ dd.ne').symm
           _ ≤ c₆*(u/v)^(2+β) := mul_le_mul (le_max_right _ _) P dd.le (zero_le_one.trans c1)

#print axioms disk_powers_of_paper
end KiwiLean.R404.Triangular.Nolin
