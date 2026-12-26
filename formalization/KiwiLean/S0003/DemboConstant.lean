import KiwiLean.S0003.Isotropic
import KiwiLean.S0003.ChartChance
import KiwiLean.S0003.TestResidual

/-! The isotropic Dembo constant and lattice probabilities. For
all d ≥ 3 the density is positive and the mesh law satisfies both
the limit and the non-asymptotic bound of (8). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

def betaRate (d : ℕ) : ℝ := d-2

def gumbelIntensity (d : ℕ) := cellDensity (uniform d) normal (betaRate d)

def representativeChance (c : ℝ) (A : Chart d) :=
  chartChance (uniform d) normal (betaRate d) c A

def negativeLabels (S : Finset (Label d)) : Finset (Label d) := by
  classical
  exact S.filter (· < 0)

lemma negative_spec {S : Finset (Label d)} {i : Label d} :
    i ∈ negativeLabels S ↔ i ∈ S ∧ i < 0 := by
  classical
  simp [negativeLabels]

def testOffsets (c : ℝ) (S : Finset (Label d)) := (negativeLabels S).image (site c)

def offsetTest (c : ℝ) (S : Finset (Label d)) (A : Chart d) :=
  chartTest (uniform d) normal (betaRate d) A (testOffsets c S)

lemma betaRate_pos (h : 3 ≤ d) : 0 < betaRate d := by
  unfold betaRate
  exact sub_pos.mpr (by exact_mod_cast show 2 < d by omega)

theorem gumbel_formula (d : ℕ) :
    gumbelIntensity d = (((d:ℝ)-2)/2)^d/(d.factorial:ℝ) *
      ∫ θ : Fin d → Direction d,
        |Matrix.det (fun i j => (θ i).val j : Matrix (Fin d) (Fin d) ℝ)|
        ∂iid (Fin d) (uniform d) := by
  unfold gumbelIntensity cellDensity detMean betaRate
  simp_rw [jac_normal]

theorem gumbel_positive (h : 3 ≤ d) : 0 < gumbelIntensity d := by
  let inst : NeZero d := ⟨by omega⟩
  exact density_pos (uniform d) normal normal_cont normal_basis (betaRate_pos h)

theorem representative_bound (h : 3 ≤ d) {c : ℝ} (cp : 0 < c)
    (A : Chart d) (a : 0 < jacobian A) :
    0 ≤ representativeChance c A / (c^d * jacobian A) ∧
    representativeChance c A / (c^d * jacobian A) ≤ gumbelIntensity d := by
  let inst : NeZero d := ⟨by omega⟩
  exact chart_bound (uniform d) normal normal_cont (betaRate_pos h).le cp A a

theorem representative_density (h : 3 ≤ d) (A : Chart d) (a : 0 < jacobian A) :
    Tendsto (fun c => representativeChance c A / (c^d * jacobian A))
      (𝓝[>] 0) (𝓝 (gumbelIntensity d)) := by
  let inst : NeZero d := ⟨by omega⟩
  exact chart_limit (uniform d) normal normal_cont (betaRate_pos h).le (by omega) A a

theorem offset_formula (h : 3 ≤ d) (c : ℝ) (S : Finset (Label d)) (A : Chart d) :
    offsetTest c S A =
      ∑ Y ∈ (testOffsets c S).powerset, (-1:ℝ)^Y.card *
        exp (-betaRate d * ∫ θ, large Y ((normal θ).comp A) ∂uniform d) := by
  let inst : NeZero d := ⟨by omega⟩
  exact symmetric_test (uniform d) normal normal_cont normal_symmetry _ _ _

theorem test_mem (h : 3 ≤ d) (c : ℝ) (S : Finset (Label d)) (A : Chart d) :
    offsetTest c S A ∈ Icc (0:ℝ) 1 ∧ representativeChance c A ∈ Icc (0:ℝ) 1 := by
  let inst : NeZero d := ⟨by omega⟩
  let F := chartForms normal A
  have C : Continuous F := normal_cont.clm_comp continuous_const
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  have L := (betaRate_pos h).le
  have U : (↑(testOffsets c S) : Set (Coord d)) ⊆ earlier d c := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,(negative_spec.mp hi).2,rfl⟩
  have P : sameProbability (uniform d) F (betaRate d) ∅ = 1 := by
    simp [sameProbability,width,breadth,large,small,cluster]
  have B := (test_le_same (uniform d) F C L ∅ (testOffsets c S)).trans P.le
  exact ⟨⟨pattern_nonneg (uniform d) F K L _,B⟩,noHit_nonneg (uniform d) F K L _,
    (noHit_le (uniform d) F K L U).trans B⟩

end Arrangement
end KiwiLean.S0003
