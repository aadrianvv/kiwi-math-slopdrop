import KiwiLean.R033.EscapeTagData
import KiwiLean.R033.EscapeGaussianWall
import KiwiLean.R033.PowerShellTails
import KiwiLean.R033.NegativeDegree

/-! The shared baseline obtained by summing both orders of the
coupling budget fits a single two-ended power wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def escapeCoat (h : ℕ) (p D : ℝ) := powerCoat (log 2) (log ((h:ℝ)+2)) p D

theorem escapeCoat_nonneg (h : ℕ) (p : ℝ) {D : ℝ} (dn : 0 ≤ D) (t : ℝ) :
    0 ≤ escapeCoat h p D t := by
  have := nearEnd_nonneg (log 2) (log ((h:ℝ)+2)) t
  exact div_nonneg dn (by positivity)

theorem escape_mesh_sum (h : ℕ) (p : ℝ) (i : Fin 4) (t : ℝ) :
    let N := prefixCover h
    let c := log ((h:ℝ)+2)
    let v := transferLevel p N
    sharpAdded univ (fun j => 3*escapeLevel h p j) (tagCenter h) i t =
      3*((∑ j ∈ range N, v j * blockProfile (log (actualStart j)) t)
        + (1 + ∑ j ∈ range N, v j) * blockProfile c t) := by
  intro N c v
  let f := fun j => 3*v j*blockProfile (log (actualStart j)) t
  let g := fun j => 3*v j*blockProfile c t
  have own : (∑ j : Fin N, f j.val) =
      3*(∑ j ∈ range N, v j*blockProfile (log (actualStart j)) t) := by
    rw [Fin.sum_univ_eq_sum_range f,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  have opp : (∑ j : Fin N, g j.val) =
      3*(∑ j ∈ range N, v j)*blockProfile c t := by
    rw [Fin.sum_univ_eq_sum_range g,Finset.mul_sum,Finset.sum_mul]
  rw [sharpAdded,Fintype.sum_option,Fintype.sum_sum_type]
  cases eq : readRev i <;> simp only [escapeLevel,tagCenter,eq,ite_true,ite_false,Bool.false_eq_true]
  · change 3*1*blockProfile c t + ((∑ j : Fin N, f j.val)+(∑ j : Fin N, g j.val)) = _
    rw [own,opp]
    ring
  change 3*1*blockProfile c t + ((∑ j : Fin N, g j.val)+(∑ j : Fin N, f j.val)) = _
  rw [own,opp]
  ring

theorem escape_algebraic_mesh {p : ℝ} (pp : 1 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ i : Fin 4, ∀ t ∈ escapeWindow h,
      sharpAdded univ (fun j => 3*escapeLevel h p j) (tagCenter h) i t ≤ escapeCoat h p D t := by
  obtain ⟨C,cn,cost⟩ := interior_mesh pp
  refine ⟨3*C,by positivity,?_⟩
  intro h wh i t ht
  have eq : nearEnd (log 2) (log ((h:ℝ)+2)) t =
      min (t-log 2) (log ((h:ℝ)+2)-t) := by
    rw [nearEnd,abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
  rw [escape_mesh_sum,escapeCoat,powerCoat,eq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cost wh t ht) (by norm_num)

def escapeGrades (F : FBM (1/2)) (n : ℕ) (p : ℝ) (z : Fin 3 → DyadicWorld F)
    (j : KacTag (terminalCut n)) : Option ℕ :=
  dyadBin (escapeLevel (terminalCut n) p j) (originalTagMark F n z j)

theorem escape_no_large (F : FBM.{0} (1/2)) {n : ℕ} (even : Even n) {p D : ℝ}
    (mesh : ∀ i : Fin 4, ∀ t ∈ escapeWindow (terminalCut n),
      sharpAdded univ (fun j => 3*escapeLevel (terminalCut n) p j) (tagCenter (terminalCut n)) i t ≤
      escapeCoat (terminalCut n) p D t)
    {z : Fin 3 → DyadicWorld F} (good : ∀ u : Fin 3, ∀ i, fullPrimitiveMatch F (2^i) (z u i))
    (pass : physicalTerminalWord F n z ∈ negativeDegree n)
    (k : ℕ) (small : ¬hasLarge k (escapeGrades F n p z)) :
    z ∈ escapeWall F (terminalCut n) (fun _ => escapeCoat (terminalCut n) p (2^k*D)) := by
  let h := terminalCut n
  let v := escapeLevel h p
  have control := no_large_controls_all v (originalTagMark F n z) (escapeLevel_pos h p) k small
  have top := true_four_raw_wall F even z good (fun x => (pass.2 x).le)
    (fun _ => escapeWindow h)
  intro i t ht
  apply (top i t ht).trans
  have base := mul_le_mul_of_nonneg_left (mesh i t ht) (by positivity : 0 ≤ (2:ℝ)^k)
  change _ ≤ escapeCoat h p (2^k*D) t
  unfold escapeCoat powerCoat
  rw [mul_div_assoc]
  apply le_trans _ base
  rw [sharpAdded,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (blockProfile_positive ..).le
  exact (mul_le_mul_of_nonneg_left (control j) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

#print axioms escape_algebraic_mesh
#print axioms escape_no_large
end KiwiLean.R033
