import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Change a whole family of sign tests simultaneously. A left or other
mark may be arbitrarily dependent: the price is the sum of one uniform
coupling miss and one strip for a *single minimum*. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Finset MeasureTheory Real

theorem normalized_joint_gap (x u v b r s:ℝ)(rp:0<r)(sp:0<s):
    |(x/(r*s)-b)-((u+v)/s-b)|=|x-r*(u+v)|/(r*s):=by
  have H:x/(r*s)-(u+v)/s=(x-r*(u+v))/(r*s):=by field_simp [rp.ne',sp.ne'];ring
  rw [sub_sub_sub_cancel_right,H,abs_div,abs_of_pos (mul_pos rp sp)]

theorem normalized_reflected_gap (x u v b r s:ℝ)(rp:0<r)(sp:0<s):
    |(-x/(r*s)-b)-(-((u+v)/s)-b)|=|x-r*(u+v)|/(r*s):=by
  have E:(-x/(r*s)-b)-(-((u+v)/s)-b)= -((x/(r*s)-b)-((u+v)/s-b)):=by ring
  rw [E,abs_neg];exact normalized_joint_gap x u v b r s rp sp

theorem finite_sign_disagreement {I:Type*}(s:Finset I)(e:s.Nonempty)
    (X Y:I→ℝ){δ:ℝ}(d0:0≤δ)
    (near:∀i∈s,|X i-Y i|≤δ)
    (h:¬((∀i∈s,0≤X i)↔(∀i∈s,0≤Y i))):|s.inf' e Y|≤δ:=by
  by_cases hx:∀i∈s,0≤X i
  · have hy:¬∀i∈s,0≤Y i:=fun h'=>h ⟨fun _=>h',fun _=>hx⟩
    push_neg at hy
    obtain ⟨j,hj,bad⟩:=hy
    apply abs_le.mpr
    constructor
    · apply (Finset.le_inf'_iff e Y).2
      intro i hi
      linarith only [(abs_le.mp (near i hi)).2,hx i hi]
    · exact (Finset.inf'_le _ hj).trans (bad.le.trans d0)
  · have hy:∀i∈s,0≤Y i:=by by_contra no;exact h ⟨fun a=>False.elim (hx a),fun b=>False.elim (no b)⟩
    push_neg at hx
    obtain ⟨j,hj,bad⟩:=hx
    rw [abs_of_nonneg ((Finset.le_inf'_iff e Y).2 hy)]
    exact (Finset.inf'_le _ hj).trans (by linarith only [(abs_le.mp (near j hj)).1,bad])

theorem price_simultaneous_sign_replacement {Ω I:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](s:Finset I)(e:s.Nonempty)
    (X Y:I→Ω→ℝ)(B:Set Ω){δ u v:ℝ}(dp:0≤δ)
    (cost:μ.real {z|∃i∈s,δ<|X i z-Y i z|}≤u)
    (strip:μ.real {z|abs (s.inf' e (fun i=>Y i z))≤δ}≤v):
    abs (μ.real (B∩{z|∀i∈s,0≤X i z})-
      μ.real (B∩{z|∀i∈s,0≤Y i z}))≤u+v:=by
  let C:Set Ω:={z|∃i∈s,δ<|X i z-Y i z|}
  let D:Set Ω:={z|abs (s.inf' e (fun i=>Y i z))≤δ}
  let H:Set Ω:=B∩{z|∀i∈s,0≤X i z}
  let K:Set Ω:=B∩{z|∀i∈s,0≤Y i z}
  have loss (z:Ω)(fail:¬((∀i∈s,0≤X i z)↔(∀i∈s,0≤Y i z))):z∈C∪D:=by
    by_cases c:z∈C
    · exact Or.inl c
    · exact Or.inr (finite_sign_disagreement s e _ _ dp (fun i hi=>le_of_not_gt (fun b=>c ⟨i,hi,b⟩)) fail)
  have f:H⊆K∪(C∪D):=by
    intro z hz;by_cases k:z∈K
    · exact Or.inl k
    · exact Or.inr (loss z (fun both=>k ⟨hz.1,both.mp hz.2⟩))
  have g:K⊆H∪(C∪D):=by
    intro z hz;by_cases h:z∈H
    · exact Or.inl h
    · exact Or.inr (loss z (fun both=>h ⟨hz.1,both.mpr hz.2⟩))
  have one:μ.real (C∪D)≤u+v:=(measureReal_union_le ..).trans (add_le_add cost strip)
  have U:μ.real H≤μ.real K+(u+v):=(measureReal_mono f (measure_ne_top μ _)).trans
      ((measureReal_union_le ..).trans (add_le_add le_rfl one))
  have L:μ.real K≤μ.real H+(u+v):=(measureReal_mono g (measure_ne_top μ _)).trans
      ((measureReal_union_le ..).trans (add_le_add le_rfl one))
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [U]⟩

#print axioms price_simultaneous_sign_replacement
end KiwiLean.R007.Gaussian
