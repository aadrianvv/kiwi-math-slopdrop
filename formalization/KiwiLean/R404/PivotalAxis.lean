import KiwiLean.R404.PivotalLinear

/-! # A separating axis for the two prescribed ends

One of the four axial lattice directions points into the half-plane
of the first end, with an absolute margin independent of the gap. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology ComplexConjugate

def along (d z : ℂ) := d.re*z.re + d.im*z.im

theorem along_neg (d z : ℂ) : along (-d) z = -along d z := by
  simp only [along,Complex.neg_re,Complex.neg_im];ring

theorem along_neg' (d z : ℂ) : along d (-z) = -along d z := by
  simp only [along,Complex.neg_re,Complex.neg_im];ring

theorem along_smul (d z : ℂ) (t : ℝ) : along d (t • z) = t * along d z := by
  simp [along]
  ring

theorem along_smul_left (d z : ℂ) (t : ℝ) : along (t • d) z = t * along d z := by
  simp [along]
  ring

theorem along_add (d z w : ℂ) : along d (z+w) = along d z + along d w := by
  simp only [along,Complex.add_re,Complex.add_im];ring

theorem along_le {d : ℂ} (unit : ‖d‖ = 1) (z : ℂ) : along d z ≤ ‖z‖ := by
  have cmp := Complex.re_le_norm (conj d * z)
  rwa [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,norm_mul,
    Complex.norm_conj,unit,one_mul] at cmp

theorem along_dist {d : ℂ} (unit : ‖d‖ = 1) (z w : ℂ) :
    along d z ≤ along d w + dist z w := by
  have cmp := along_le unit (z-w)
  rw [sub_eq_add_neg,along_add,along_neg',← sub_eq_add_neg z,← dist_eq_norm] at cmp
  linarith

theorem along_sq (d : ℂ) : along d d = ‖d‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];rfl

theorem dividing_axis {b c : ℂ} (bu : ‖b‖ = 1) (cu : ‖c‖ = 1) (apart : 0 < dist b c) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ along d b = dist b c / 2 ∧ along (-d) c = dist b c / 2 := by
  let d := ((dist b c)⁻¹:ℝ) • (b-c)
  have s : ‖d‖ = 1 := by
    rw [show d = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr apart),
      ← dist_eq_norm,inv_mul_cancel₀ apart.ne']
  have bb := along_sq b
  have cc := along_sq c
  have bc := along_sq (b-c)
  rw [bu] at bb
  rw [cu] at cc
  rw [← dist_eq_norm] at bc
  have p : along (b-c) b = dist b c ^ 2 / 2 ∧ -along (b-c) c = dist b c ^ 2 / 2 := by
    simp only [along,Complex.sub_re,Complex.sub_im] at *
    constructor <;> linarith only [bb,cc,bc]
  refine ⟨d,s,?_,?_⟩
  · unfold d
    rw [along_smul_left,p.1]
    field_simp
  unfold d
  rw [along_neg,along_smul_left,← mul_neg,p.2]
  field_simp

theorem center_neg (v : Site) : center (-v) = -center v := by
  apply Complex.ext <;> simp [center,asComplex,equilateral] <;> ring

theorem center_nsmul (v : Site) (n : ℕ) : center (n • v) = (n:ℝ) • center v := by
  induction n with
  | zero => apply Complex.ext <;> simp [center,asComplex,equilateral]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_smul,one_smul,← ih,center,equilateral_add]
    rfl

theorem pick_axis {d : ℂ} (unit : ‖d‖ = 1) :
    ∃ v : Site, adjacent 0 v ∧ ‖center v‖ = 1 ∧ 1/4 ≤ along d (center v) := by
  have direction (v : Site) (adj : adjacent 0 v) (one : ‖center v‖ = 1)
      (le : 1/4 ≤ |along d (center v)|) :
      ∃ v : Site, adjacent 0 v ∧ ‖center v‖ = 1 ∧ 1/4 ≤ along d (center v) := by
    rcases le_abs.mp le with l|l
    · exact ⟨v,adj,one,l⟩
    refine ⟨-v,?_,by rw [center_neg,norm_neg,one],by rw [center_neg,along_neg'];linarith⟩
    simp only [adjacent,Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at adj ⊢
    omega
  have e : center (1,0) = 1 := by apply Complex.ext <;> simp [center,asComplex,equilateral]
  have n : center (0,1) = ⟨1/2,√3/2⟩ := by apply Complex.ext <;> simp [center,asComplex,equilateral]
  by_cases r : 1/4 ≤ |d.re|
  · apply direction (1,0) (by norm_num [adjacent]) (by rw [e,norm_one])
    simpa [along,e] using r
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply direction (0,1) (by norm_num [adjacent])
  · rw [n,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
    change 1/2*(1/2)+√3/2*(√3/2) = (1:ℝ)^2
    linarith only [t]
  rw [n]
  by_contra! h
  change |d.re*(1/2) + d.im*(√3/2)| < 1/4 at h
  have eq := along_sq d
  rw [unit,along] at eq
  have low := abs_lt.mp (not_le.mp r)
  have m := abs_lt.mp h
  have hi : |d.im*√3| ≤ 3/4 := abs_le.mpr (by constructor <;> linarith)
  have sq := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow,t] at sq
  have a := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp r).le 2
  rw [sq_abs] at a
  linarith only [eq,sq,a]

#print axioms dividing_axis
#print axioms pick_axis
end KiwiLean.R404.Triangular.PivotalAngle
