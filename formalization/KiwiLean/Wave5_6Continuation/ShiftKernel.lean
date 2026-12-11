import KiwiLean.Wave5_6Continuation.BoundedMeas
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Basic

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

abbrev Tape (m : ℕ) := Fin m → I

def slide {m r k : ℕ} (a : Tape (m+r)) (j : ℕ) (h : j+k ≤ m+r) : Tape k :=
  fun i => a ⟨j+i.val,by have := i.isLt; omega⟩

def tapeSnoc {m : ℕ} (a : Tape m) (t : I) : Tape (m+1) :=
  Fin.snoc (α:=fun _ => I) a t

def tapeCons {m : ℕ} (t : I) (a : Tape m) : Tape (m+1) :=
  Fin.cons (α:=fun _ => I) t a

def takeStep {m : ℕ} (p : Tape m × I) : Tape m :=
  fun i => tapeSnoc p.1 p.2 i.succ

theorem measurable_snoc (m : ℕ) : Measurable (fun p : Tape m × I => tapeSnoc p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [tapeSnoc,Fin.snoc_last] using (measurable_snd (α:=Tape m) (β:=I))
  · simp only [tapeSnoc,Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp
      (measurable_fst (α:=Tape m) (β:=I))

theorem measurable_takeStep (m : ℕ) : Measurable (takeStep (m:=m)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.succ).comp (measurable_snoc m)

def shiftOp {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w) (hwb : ∀ a, ‖w a‖ ≤ 1) :
    End (BM (Tape m)) :=
  kernelOperator volume (fun p => w (tapeSnoc p.1 p.2)) (hw.comp (measurable_snoc m))
    (fun p => hwb (tapeSnoc p.1 p.2)) takeStep (measurable_takeStep m)

theorem shiftOp_apply {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w) (hwb : ∀ a, ‖w a‖ ≤ 1)
    (f : BM (Tape m)) (x : Tape m) :
    (shiftOp w hw hwb f).val x = ∫ y : I, w (tapeSnoc x y) * f.val (takeStep (x,y)) := rfl

def windowProd {m r : ℕ} (w : Tape (m+1) → ℂ) (x : Tape m) (y : Tape r) : ℂ :=
  ∏ j : Fin r, w (slide (Fin.append x y) j.val (by have := j.isLt; omega))

def windowEnd {m r : ℕ} (x : Tape m) (y : Tape r) : Tape m :=
  slide (Fin.append x y) r (by omega)

theorem measurable_slide_append {m r k : ℕ} (j : ℕ) (h : j+k ≤ m+r) :
    Measurable (fun p : Tape m × Tape r => slide (Fin.append p.1 p.2) j h) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : j+i.val < m
  · have H : ∀ p : Tape m × Tape r, slide (Fin.append p.1 p.2) j h i = p.1 ⟨j+i.val,hi⟩ := by
      intro p
      exact Fin.append_left p.1 p.2 ⟨j+i.val,hi⟩
    simp only [H]
    exact (measurable_pi_apply _).comp measurable_fst
  · have H : ∀ p : Tape m × Tape r, slide (Fin.append p.1 p.2) j h i =
          p.2 ⟨j+i.val-m,by have := i.isLt; omega⟩ := by
      intro p
      have he : (⟨j+i.val, by have := i.isLt; omega⟩ : Fin (m+r)) =
          Fin.natAdd m (⟨j+i.val-m,by have := i.isLt; omega⟩ : Fin r) :=
        Fin.ext (by change j+i.val = m+(j+i.val-m); omega)
      unfold slide
      rw [he,Fin.append_right]
    simp only [H]
    exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_windowProd {m r : ℕ} {w : Tape (m+1) → ℂ} (hw : Measurable w) :
    Measurable (fun p : Tape m × Tape r => windowProd w p.1 p.2) := by
  unfold windowProd
  exact Finset.measurable_prod _ fun j _ => hw.comp (measurable_slide_append _ _)

theorem norm_windowProd {m r : ℕ} {w : Tape (m+1) → ℂ} (h : ∀ a, ‖w a‖ ≤ 1)
    (x : Tape m) (y : Tape r) : ‖windowProd w x y‖ ≤ 1 := by
  rw [windowProd,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _)

theorem windowEnd_same {m : ℕ} (x y : Tape m) : windowEnd x y = y := by
  funext i
  exact Fin.append_right x y i

end
end KiwiLean.Wave5_6.Continuation
