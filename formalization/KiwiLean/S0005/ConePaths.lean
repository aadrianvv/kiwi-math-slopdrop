import KiwiLean.S0005.ConePair
import KiwiLean.S0005.CutWindows

/-! # Two path segments viewed from the ends of the separating gap -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory ProbabilityTheory Set Filter Cut
set_option autoImplicit false

def branchPath (b d : ℝ) (w : PathSpace) : PathSpace :=
  ⟨fun u => readPath (b+(d-b)*u) w - readPath b w,
    (read_cont.comp (show Continuous (fun u : unitInterval => (b+(d-b)*u,w))
      by fun_prop)).sub continuous_const⟩

theorem branch_apply (b d : ℝ) (w : PathSpace) (u : unitInterval) :
    branchPath b d w u = readPath (b+(d-b)*u) w - readPath b w := rfl

def branches (a b : ℝ) (w : PathSpace) :=
  (branchPath a 0 w,branchPath b 1 w)

def pocket (K : ℝ) (w : PathSpace) (u v : ℝ) :=
  readPath u w = readPath v w ∧
    ∀ x ∈ Icc u v, wedge K (readPath x w - readPath u w)

variable {a b d u v K : ℝ} {w : PathSpace}

theorem branch_meas {s t : ℝ} (hb : b ∈ Icc s t) (hd : d ∈ Icc s t) :
    Measurable[window readPath s t] (branchPath b d) := by
  let := window readPath s t
  apply ContinuousMap.measurable_iff_eval.mpr
  intro i
  have x : b+(d-b)*i ∈ Icc s t := by
    constructor
    · nlinarith [i.2.1,i.2.2,hb.1,hd.1]
    · nlinarith [i.2.1,i.2.2,hb.2,hd.2]
  exact win_diff (W:=readPath) x hb

theorem branches_meas (ha : 0 ≤ a) (hb : b ≤ 1) :
    Measurable[window readPath 0 a ⊔ window readPath b 1] (branches a b) := by
  let := window readPath 0 a ⊔ window readPath b 1
  exact ((branch_meas ⟨ha,le_rfl⟩ ⟨le_rfl,ha⟩).mono le_sup_left le_rfl).prodMk
    ((branch_meas ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩).mono le_sup_right le_rfl)

theorem pocket_collision (h : pocket K w u v) (hu : 0 ≤ u) (hv : v ≤ 1)
    (ua : u < a) (ab : a < b) (bv : b < v) :
    collision K (branches a b w) (readPath b w - readPath a w) := by
  have ap := hu.trans_lt ua
  have bp := sub_pos.mpr (bv.trans_le hv)
  let i : unitInterval := ⟨(a-u)/a,div_nonneg (sub_nonneg.mpr ua.le) ap.le,
    (div_le_one ap).mpr (by linarith)⟩
  let j : unitInterval := ⟨(v-b)/(1-b),div_nonneg (sub_nonneg.mpr bv.le) bp.le,
    (div_le_one bp).mpr (by linarith)⟩
  have l : a+(0-a)*i = u := by change a+(0-a)*((a-u)/a) = u; field_simp; ring
  have r : b+(1-b)*j = v := by
    change b+(1-b)*((v-b)/(1-b)) = v
    rw [mul_div_cancel₀ _ bp.ne']
    ring
  refine ⟨i,j,?_,?_,?_⟩
  · intro x hx
    have le : (x:ℝ) ≤ i := hx
    simp only [branches,branch_apply,l,sub_sub_sub_cancel_right]
    exact h.2 (a+(0-a)*x) ⟨by nlinarith,by nlinarith [x.2.1]⟩
  · intro x hx
    have le : (x:ℝ) ≤ j := hx
    simp only [branches,branch_apply,r,sub_sub_sub_cancel_right,← h.1]
    exact h.2 (b+(1-b)*x) ⟨by nlinarith [x.2.1],by nlinarith⟩
  simp only [branches,branch_apply,l,r,h.1]
  abel

#print axioms pocket_collision
end KiwiLean.S0005.Ends
