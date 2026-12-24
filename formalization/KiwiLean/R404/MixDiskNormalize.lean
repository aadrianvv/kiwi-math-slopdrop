import KiwiLean.R404.MixDiskTest

/-! # The disk normalization stays positive on the inner square scale -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {R : ℝ} {w u v : Config} {r b s t : ℕ}
open Real

theorem disk_landed (inside : 2*R ≤ t) (u : Config) (hit : u ∈ frozen 0 0 t) :
    u ∈ alternating (diskExit R) := by
  obtain ⟨A,_⟩ := (at_origin ..).mp ((frozen_center ..).mp hit)
  apply alternating_mono _ (show u ∈ alternating {z | latticeDist 0 z=t} from ⟨A⟩)
  intro z hz
  have eq : latticeDist 0 z = t := hz
  have bd := PivotalAngle.box_metric z
  rw [eq] at bd
  exact (show R ≤ euclideanRadius z by linarith only [inside,bd])

theorem disk_floor {K : ℝ} {N : ℕ} (H : Rates K N) (nt : N ≤ t) (rp : 0 ≤ R)
    (high : R ≤ 5*t) :
    1/(K^2 * 10^(5/4:ℝ)) ≤ diskProbe R 0 t univ := by
  have kp := zero_lt_one.trans_le H.k1
  have tp := H.np.trans nt
  have pos := H.positive nt tp
  have ten : ratio 0 t = (10:ℝ)^(5/4:ℝ) * ratio 0 (10*t) := by
    unfold ratio
    rw [← mul_rpow (by norm_num) (by positivity),Nat.cast_mul,show (↑(10:ℕ):ℝ) = 10 by norm_num]
    congr 1
    have tpos : 0 < (t:ℝ) := by positivity
    field_simp
  have key : charge 0 t ≤ K^2 * 10^(5/4:ℝ) * charge 0 (10*t) := by
    apply (H.upper tp).trans
    rw [ten]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.lower (by omega) (by omega : 0 < 10*t)) (by positivity : 0 ≤ (10:ℝ)^(5/4:ℝ))) kp.le).trans_eq
    ring
  rw [diskProbe,inter_univ,annulus_zero rp,div_le_div_iff₀ (by positivity) pos,one_mul,mul_comm _ (K^2*_)]
  apply key.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have size : 2*R ≤ (↑(10*t):ℝ) := by push_cast;linarith
  exact measureReal_mono (disk_landed size)

theorem probe_relation {E : Set Config} (pos : 0 < charge s t) :
    diskProbe R s t E = diskProbe R s t univ * diskLaw R s E := by
  unfold diskProbe diskLaw
  rw [inter_univ]
  by_cases zero : mass (annulus R s) = 0
  · have eq := le_antisymm ((show mass (annulus R s ∩ E) ≤ mass (annulus R s) from
      measureReal_mono inter_subset_left).trans_eq zero) (mass_nn _)
    simp [zero,eq]
  field_simp

theorem diskLaw_range (R : ℝ) (s : ℕ) (E : Set Config) : diskLaw R s E ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (mass_nn _) (mass_nn _),div_le_one_of_le₀
    (measureReal_mono inter_subset_left) (mass_nn _)⟩

theorem probe_transfer {E : Set Config} {c δ ε : ℝ} (cp : 0 < c) (gap : δ+δ ≤ c*ε)
    (p : 0 < charge 0 t) (q : 0 < charge s t)
    (low : c ≤ diskProbe R 0 t univ)
    (test : |diskProbe R 0 t E - diskProbe R s t E| < δ)
    (unit : |diskProbe R 0 t univ - diskProbe R s t univ| < δ) :
    |diskLaw R 0 E - diskLaw R s E| < ε := by
  have bound := diskLaw_range R s E
  have bd := mul_le_mul unit.le bound.2 bound.1 (lt_of_le_of_lt (abs_nonneg _) unit).le
  rw [mul_one,← abs_of_nonneg bound.1,← abs_mul] at bd
  apply lt_of_mul_lt_mul_left _ (cp.trans_le low).le
  have pos : 0 < ε := pos_of_mul_pos_right (lt_of_lt_of_le
    (add_pos ((abs_nonneg _).trans_lt unit) ((abs_nonneg _).trans_lt unit)) gap) cp.le
  rw [← abs_of_nonneg (cp.trans_le low).le,← abs_mul,abs_of_nonneg (cp.trans_le low).le]
  rw [probe_relation p,probe_relation q] at test
  apply lt_of_lt_of_le _ (gap.trans (mul_le_mul_of_nonneg_right low pos.le))
  rw [show diskProbe R 0 t univ * (diskLaw R 0 E - diskLaw R s E) =
    diskProbe R 0 t univ * diskLaw R 0 E - diskProbe R s t univ * diskLaw R s E -
      (diskProbe R 0 t univ - diskProbe R s t univ) * diskLaw R s E by ring]
  exact (abs_sub ..).trans_lt (add_lt_add_of_lt_of_le test bd)

#print axioms disk_floor
#print axioms probe_transfer
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
