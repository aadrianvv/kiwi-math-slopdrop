import KiwiLean.R033.SechMeshCell
import KiwiLean.R033.SechUniformWall
import KiwiLean.R033.SechGrid

/-! A uniform mesh-to-continuum comparison. Each cell has an
exponentially small error and one constant displacement suffices
for the entire continuous test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem gridCell_cover (n : ℕ) {h t : ℝ} (tp : 0 < t) (tn : t ≤ n*h) :
    ∃ i : Fin n, t ∈ Icc (((i.succ.val : ℝ)*h)-h) ((i.succ.val : ℝ)*h) := by
  induction n with
  | zero =>
    simp at tn
    exact (tp.not_ge tn).elim
  | succ n ih =>
    by_cases g : t ≤ (n:ℝ)*h
    · obtain ⟨i,it⟩ := ih g
      exact ⟨i.castSucc,it⟩
    refine ⟨Fin.last n,?_,tn⟩
    simp only [Fin.val_succ,Fin.val_last,Nat.cast_add,Nat.cast_one]
    linarith

theorem sech_grid_survival (G : PathLaw stationary) (n : ℕ) {h : ℝ} (hp : 0 ≤ h) :
    survival G.samples G.μ (n*h) ≤ sechGridPrice G (n+1) h := by
  refine measureReal_mono fun w hw i => hw _ ⟨by positivity,?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val ≤ n by omega)) hp

theorem sech_grid_continuum (G : PathLaw stationary) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {h D : ℝ}, 0 < h → h ≤ 1 → 0 ≤ D →
      sechGridPrice G (n+1) h ≤
        exp (C*(n*h+1)*h*D) * survival G.samples G.μ (n*h) + n*C*exp (-D) := by
  obtain ⟨B,bp,tail⟩ := gridCellFailure_tail G
  obtain ⟨L,lp,wall⟩ := sech_uniform_wall G
  let C := 1 + B + L * exp 1
  have bc : B ≤ C := by unfold C; linarith [mul_nonneg lp (exp_pos 1).le]
  have lc : L * exp 1 ≤ C := by unfold C; linarith
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n h D hp hu dp
  let A := below G.X (Icc 0 (n*h)) (fun _ => exp 1*h*D)
  let E := fun i : Fin n => G.path ⁻¹' gridCellFailure (i.succ.val*h) h D
  have sub : {w | ∀ i : Fin (n+1), G.X ((i.val : ℝ) * h) w ≤ 0} ⊆ A ∪ ⋃ i, E i := by
    intro w hw
    by_cases bad : w ∈ ⋃ i, E i
    · exact Or.inr bad
    left
    intro t ht
    rcases ht.1.eq_or_lt with rfl|tp
    · have e := hw 0
      simp only [Fin.val_zero,Nat.cast_zero,zero_mul] at e
      exact e.trans (by positivity)
    obtain ⟨i,it⟩ := gridCell_cover n tp ht.2
    by_contra ht
    exact bad (mem_iUnion.mpr ⟨i,hw i.succ,fun good => ht (good t it)⟩)
  have f : G.μ.real A ≤ exp (C*(n*h+1)*h*D) * survival G.samples G.μ (n*h) := by
    refine (wall (T := n*h) (b := exp 1*h*D) (by positivity) (by positivity)).trans ?_
    have e : L*(n*h+1)*(exp 1*h*D) ≤ C*(n*h+1)*h*D := by
      rw [show L*(n*h+1)*(exp 1*h*D) = L*exp 1*(n*h+1)*h*D by ring]
      gcongr
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) measureReal_nonneg
  have b : G.μ.real (⋃ i, E i) ≤ n*C*exp (-D) := by
    refine (measureReal_iUnion_fintype_le E).trans ?_
    refine (Finset.sum_le_sum (fun (i : Fin n) _ =>
      tail ((i.succ.val:ℝ)*h) hu dp)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    gcongr
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add f b))

#print axioms sech_grid_continuum
end KiwiLean.R033
