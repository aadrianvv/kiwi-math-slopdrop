import KiwiLean.P5e.PolarPositive
import KiwiLean.P5e.PolarRestrict
import KiwiLean.P5e.SpectralFirst

/-! Spectral conversion separated from the independent local mean
value theorem, so the two analytic arguments can be checked separately. -/
namespace KiwiLean.P5e.Cone.Mesh
open InnerProductSpace Real KiwiLean.P5e.Squash
noncomputable section

variable {d : ℕ} {K : Set (Space d)} {φ : Directions d → ℝ} {a p : ℝ}
    {f : Space d → ℝ} {v : Space d}

def firstDirichlet (K : Set (Space d)) := sInf (dirichletSpectrum K)

theorem positive_degree_root (hd : 2 ≤ d) (ha : 0 < a) :
    0 < spectralDegree d a ∧ a = spectralDegree d a * (spectralDegree d a + (d:ℝ) - 2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ (d:ℝ)/2-1 := by linarith
  unfold spectralDegree
  constructor
  · exact sub_pos.mpr ((Real.lt_sqrt hn).mpr (by linarith))
  · have hh := Real.sq_sqrt (show 0 ≤ a+((d:ℝ)/2-1)^2 by positivity)
    linarith only [hh]

theorem DirichletMode.to_mean (h : DirichletMode K a φ) (hd : 2 ≤ d)
    (hk : Pointed K) (ha : 0 < a)
    (hm : ∀ g : Space d → ℝ, Continuous g → HarmonicOnNhd g Kᶜ → SphereMean K g) :
    Mode K (spectralDegree d a) (homogeneousLift (spectralDegree d a) φ) := by
  obtain ⟨hq,he⟩ := positive_degree_root hd ha
  have hc := lift_cont h.cont hq
  obtain ⟨u,hu⟩ := h.nonzero
  refine ⟨hc,fun _ hz ↦ h.lift_zero hk _ hz,fun r hr x ↦ lift_smul _ _ hr x,
    hm _ hc (h.harmonic hk he),u.val,?_⟩
  rwa [lift_unit]

theorem HarmonicPrice.polar_spectrum [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ K)
    (hm : ∀ g : Space d → ℝ, Continuous g → (SphereMean K g ↔ HarmonicOnNhd g Kᶜ)) :
    dirichletSpectrum K = meanSpectrum K := by
  have hh {q : ℝ} {g : Space d → ℝ} (hg : Mode K q g) :
      DirichletMode K (q*(q+(d:ℝ)-2)) (angularPart g) :=
    hg.dirichlet_of_harmonic hk ((hm _ hg.cont).mp hg.mean)
  have hp := (h.range hk hv).1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < p*(p+(d:ℝ)-2) := mul_pos hp (by linarith)
  apply Set.Subset.antisymm
  · rintro a ⟨φ,hφ⟩
    have ha := hφ.pos_of_positive_mode (hh h.mode) hb
      (fun u hu ↦ (h.positive u.val).mp hu)
    exact ⟨spectralDegree d a,_,hφ.to_mean hd hk ha (fun g hg ↦ (hm g hg).mpr),
      (positive_degree_root hd ha).2⟩
  · rintro _ ⟨q,g,hg,rfl⟩
    exact ⟨_,hh hg⟩

#print axioms positive_degree_root
#print axioms HarmonicPrice.polar_spectrum
end
end KiwiLean.P5e.Cone.Mesh
