import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # A continuous square filling of any compatible four circle arcs
The transfinite bilinear patch is used only as a continuous map.
No extension of a marked boundary homeomorphism or ambient Schoenflies theorem is needed. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric
def mix (t : ℝ) (u v : ℂ) : ℂ := ((1-t:ℝ):ℂ)*u + (t:ℂ)*v
@[simp] theorem mix_zero (u v : ℂ) : mix 0 u v=u := by simp [mix]
@[simp] theorem mix_one (u v : ℂ) : mix 1 u v=v := by simp [mix]
theorem cMix {X : Type*} [TopologicalSpace X] {t : X→ℝ} {u v : X→ℂ}
    (ct : Continuous t) (cu : Continuous u) (cv : Continuous v) : Continuous (fun x => mix (t x) (u x) (v x)) :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub ct)).mul cu).add ((Complex.continuous_ofReal.comp ct).mul cv)
def patch (l r b t : ℝ→ℂ) (p : ℝ×ℝ) : ℂ :=
  mix p.1 (l p.2) (r p.2) + mix p.2 (b p.1) (t p.1) -
    mix p.2 (mix p.1 (l 0) (r 0)) (mix p.1 (l 1) (r 1))
theorem patch_continuous {l r b t : ℝ→ℂ} (cl : Continuous l) (cr : Continuous r)
    (cb : Continuous b) (ct : Continuous t) : Continuous (patch l r b t) :=
  ((cMix continuous_fst (cl.comp continuous_snd) (cr.comp continuous_snd)).add
    (cMix continuous_snd (cb.comp continuous_fst) (ct.comp continuous_fst))).sub
    (cMix continuous_snd (cMix continuous_fst continuous_const continuous_const)
      (cMix continuous_fst continuous_const continuous_const))
theorem patch_edges {l r b t : ℝ→ℂ} (bl : b 0=l 0) (tl : t 0=l 1)
    (br : b 1=r 0) (tr : t 1=r 1) (s : ℝ) :
    patch l r b t (0,s)=l s ∧ patch l r b t (1,s)=r s ∧
    patch l r b t (s,0)=b s ∧ patch l r b t (s,1)=t s := by
  simp only [patch,mix_zero,mix_one,tl,tr,bl,br,add_sub_cancel_right]
  exact ⟨True.intro,True.intro,add_sub_cancel_left _ _,add_sub_cancel_left _ _⟩
def clipDisk (z : ℂ) : ℂ := z/(max 1 ‖z‖:ℝ)
theorem clipDisk_nonzero (z : ℂ) : ((max 1 ‖z‖:ℝ):ℂ)≠0 := by
  exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
theorem clipDisk_continuous : Continuous clipDisk := continuous_id.div
  (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)) clipDisk_nonzero
theorem clipDisk_bound (z : ℂ) : ‖clipDisk z‖≤1 := by
  rw [clipDisk,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (le_max_left 1 ‖z‖)),
    div_le_iff₀ (zero_lt_one.trans_le (le_max_left 1 ‖z‖)),one_mul]
  exact le_max_right .. 
theorem clipDisk_fixed {z : ℂ} (hz : ‖z‖≤1) : clipDisk z=z := by
  simp only [clipDisk,max_eq_left hz,Complex.ofReal_one,div_one]
#print axioms patch_edges
#print axioms clipDisk_bound
end KiwiLean.R404.RingTransfer
