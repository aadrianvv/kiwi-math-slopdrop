import KiwiLean.R404.Dec24NolinSquareStitch
import KiwiLean.R404.Dec24NolinLengthExpansion
/-! The characteristic-length amplification in Nolin's Remark 36 is proved
from the elementary finite-strip construction. We invoke only the same
(3.4) strip and lower (7.13) supplies at the two fixed thresholds; no
uniform constants across thresholds, compactness or extra arm comparisons. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory RectPivotal

private theorem four_le_char {ε q g η:ℝ}(P:PublishedStrips ε q g η){p:Bias}
    (off:(p:ℝ)≠1/2)(near:|(p:ℝ)-1/2|<η)(close:|(p:ℝ)-1/2|<g/16):4≤nolinLength ε p := by
  by_contra! h
  let L:=nolinLength ε p
  have rb:(L:ℝ)≤4:=by exact_mod_cast h.le
  have x:(L:ℝ)^2≤(16:ℝ):=by
    convert pow_le_pow_left₀ (Nat.cast_nonneg L) rb 2 using 1 <;> norm_num
  have prior:=P.product p off near
  have bound:g≤|(p:ℝ)-1/2| *16:=calc
    g≤|(p:ℝ)-1/2| *(L:ℝ)^2*axialFour L:=prior
    _≤|(p:ℝ)-1/2| *(L:ℝ)^2:=mul_le_of_le_one_right (by positivity) (show axialFour L≤1 from measureReal_le_one)
    _≤_:=mul_le_mul_of_nonneg_left x (abs_nonneg _)
  linarith only [bound,close]

theorem length_amplification_from_strips
    (family:∀ ε:ℝ,0<ε→ε<1/2→∃ q g η:ℝ,PublishedStrips ε q g η):
    PublishedLengthAmplification := by
  intro ε ep eh M Mp
  obtain ⟨q,g,η,P⟩:=family ε ep eh
  let j:=⌈M⌉₊+1
  have jp:0<j:=by dsimp [j];omega
  have Mj:M≤(j:ℝ):=(Nat.le_ceil M).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let a:=q^(2*(2*j)+1)
  have ap:0<a:=pow_pos P.positive_q _
  let ε':=min (ε/2) (a/2)
  have ep':0<ε':=lt_min (half_pos ep) (half_pos ap)
  have eh':ε'<1/2:=(min_le_left _ _).trans_lt ((half_lt_self ep).trans eh)
  obtain ⟨q',g',η',P'⟩:=family ε' ep' eh'
  let ν:=min η (min η' (g/16))
  have vp:0<ν:=lt_min P.near (lt_min P'.near (div_pos P.positive_g (by norm_num)))
  use ε',ep',eh',ν,vp
  intro p off close
  let L:=nolinLength ε p
  let L':=nolinLength ε' p
  have nη:|(p:ℝ)-1/2|<η:=close.trans_le (min_le_left _ _)
  have nη':|(p:ℝ)-1/2|<η':=close.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have n16:|(p:ℝ)-1/2|<g/16:=close.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have L4:4≤L:=four_le_char P off nη n16
  let fail (e:ℝ):Set ℕ:={n|0<n ∧ (siteLaw (minority p)).real (relaxedHorizontal 0 0 n n)≤e}
  have nz:L'≠0:=by
    intro z
    have prime:=P'.product p off nη'
    change g'≤|(p:ℝ)-1/2| *(L':ℝ)^2*axialFour L' at prime
    rw [z] at prime
    simp only [Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul] at prime
    exact (not_le_of_gt P'.positive_g) prime
  have nonempty:(fail ε').Nonempty:=by
    rcases (fail ε').eq_empty_or_nonempty with h|h
    · exfalso
      apply nz
      change sInf (fail ε')=0
      rw [h,Nat.sInf_empty]
    · exact h
  have fail':L'∈fail ε':=Nat.sInf_mem nonempty
  have f':(siteLaw (minority p)).real (relaxedHorizontal 0 0 L' L')≤ε':=fail'.2
  have pos':0<L':=fail'.1
  by_contra! tooSmall
  have bound:L'≤j*L:=by
    have r:(L':ℝ)≤(j:ℝ)*(L:ℝ):=tooSmall.le.trans (mul_le_mul_of_nonneg_right Mj (Nat.cast_nonneg L))
    exact_mod_cast r
  by_cases earlier:L'<L
  · have f:L'∈fail ε:=⟨pos',f'.trans ((min_le_left _ _).trans (half_le_self ep.le))⟩
    exact (not_le_of_gt earlier) (show L≤L' from Nat.sInf_le f)
  · have bd:=nolin_scaled_square P p L4 jp (le_of_not_gt earlier) bound
    exact (not_le_of_gt (show ε'<a from (min_le_right _ _).trans_lt (half_lt_self ap))) (bd.trans f')
#print axioms length_amplification_from_strips
end KiwiLean.R404.Triangular.OrdinaryArms
