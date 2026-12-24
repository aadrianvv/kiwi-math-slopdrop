import KiwiLean.R404.Dec23ContinuousLawAction
import KiwiLean.R404.Dec23IntegerDiskClock
import KiwiLean.R404.Dec23GPSPhysicalDilation
/-! An integer-mesh state at one bias sequence is a genuine comparison
law at each positive multiple of a real spatial scale. This preserves
the exact same discrete Bernoulli parameter, not a rounded tilt. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real MeasureTheory Metric DiskThreshold GPSMarks
open scoped ENNReal Topology
def roundFactor (c:Factor){R:ℝ} (rp:0<R):Factor:=⟨(integerRadius (c.val*R):ℝ)/R,div_pos (integerRadius_pos _) rp⟩
theorem round_factor_limit (c:Factor){R:ℕ→ℝ}(rp:∀i,0<R i) (big:Tendsto R atTop atTop):
    Tendsto (fun n=>roundFactor c (rp n)) atTop (𝓝 c):=by
  apply tendsto_subtype_rng.mpr
  have divg:Tendsto (fun n=>c.val*R n) atTop atTop:=big.const_mul_atTop c.property
  have s:=(integerRadius_ratio.comp divg).mul_const c.val
  rw [one_mul] at s
  apply s.congr
  intro n
  change (integerRadius (c.val*R n):ℝ)/(c.val*R n)*c.val=(integerRadius (c.val*R n):ℝ)/R n
  field_simp [c.property.ne',(rp n).ne']

def natBiasLaw (q:ℕ→Bias) (n:ℕ):ProbabilityMeasure State:=
  meshStateLaw (⟨(n+1:ℕ),by exact_mod_cast Nat.zero_lt_succ n⟩,q n)
theorem round_anchor_law {q:ℕ→Bias}{v:ProbabilityMeasure State}(law:Tendsto (natBiasLaw q) atTop (𝓝 v))
    (c:Factor){R:ℕ→ℝ}(rp:∀i,0<R i) (big:Tendsto R atTop atTop):
    Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,q ⌊c.val*R n⌋₊)) atTop (𝓝 (v.map (dilate c))):=by
  apply weak_law_dilate (round_factor_limit c rp big) rp
  apply (law.comp (tendsto_nat_floor_atTop.comp (big.const_mul_atTop c.property))).congr
  intro n
  have sz:(roundFactor c (rp n)).val*R n=integerRadius (c.val*R n):=div_mul_cancel₀ _ (rp n).ne'
  apply congrArg meshStateLaw
  exact Prod.ext (Subtype.ext sz.symm) rfl

theorem round_anchor_bias {q:ℕ→Bias}{u:ℝ}
    (law:Tendsto (fun n:ℕ=>((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 u))
    (c:Factor){R:ℕ→ℝ}(rp:∀i,0<R i) (big:Tendsto R atTop atTop):
    Tendsto (fun n=>((q ⌊c.val*R n⌋₊:ℝ)-1/2)*(R n)^(3/4:ℝ)) atTop (𝓝 (u/c.val^(3/4:ℝ))):=by
  have sc:=round_factor_limit c rp big
  have rc:Tendsto (fun n=>(roundFactor c (rp n)).val) atTop (𝓝 c.val):=tendsto_subtype_rng.mp sc
  have pow:=rc.rpow_const (p:=(3/4:ℝ)) (Or.inl c.property.ne')
  have out:=(law.comp (tendsto_nat_floor_atTop.comp (big.const_mul_atTop c.property))).div pow (Real.rpow_pos_of_pos c.property _).ne'
  apply out.congr
  intro n
  let m:ℝ:=integerRadius (c.val*R n)
  have mp:0<m:=integerRadius_pos _
  change (((q ⌊c.val*R n⌋₊:ℝ)-1/2)*m^(3/4:ℝ))/(m/R n)^(3/4:ℝ)=_
  rw [Real.div_rpow mp.le (rp n).le,div_div_eq_mul_div]
  field_simp [(Real.rpow_pos_of_pos mp (3/4:ℝ)).ne']

theorem dilate_one_law_continuous (v:ProbabilityMeasure State){c:Factor}{b:ℕ→Factor}
    (lim:Tendsto b atTop (𝓝 c)):Tendsto (fun n=>v.map (dilate (b n))) atTop (𝓝 (v.map (dilate c))):=
  DiskRounding.parameter_law dilate continuous_dilate v lim

#print axioms round_anchor_law
#print axioms round_anchor_bias
#print axioms dilate_one_law_continuous
end KiwiLean.R404.Triangular.GPSPlane