import KiwiLean.R007.ExactGridOffsetLimit
/-! Global bound on moving deterministic offsets for ALL late cut and
slope tests in a fixed macroscopic interval. Tests are allowed to be
repeated, dense, or countably infinite. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem one_mark_change {I:Type*}(t:I→ℝ){B:ℝ}(bp:0≤B)(tc:∀i,|t i|≤B)
    (a b δ a' b' δ':ℝ)(j:Option I):
    |markOffset t a b δ j-markOffset t a' b' δ' j|≤|a-a'|+|b-b'|+(1+B)*|δ-δ'|:=by
  cases j with
  | none=>
    change |(a+δ)-(a'+δ')|≤_
    rw [show (a+δ)-(a'+δ')=(a-a')+(δ-δ') by ring]
    have K:=abs_add_le (a-a') (δ-δ')
    nlinarith only[K,abs_nonneg (b-b'),mul_nonneg bp (abs_nonneg (δ-δ'))]
  | some i=>
    change |(b+t i*δ)-(b'+t i*δ')|≤_
    rw [show (b+t i*δ)-(b'+t i*δ')=(b-b')+t i*(δ-δ') by ring]
    have K:=abs_add_le (b-b') (t i*(δ-δ'));rw [abs_mul] at K
    have H:=mul_le_mul_of_nonneg_right (tc i) (abs_nonneg (δ-δ'))
    nlinarith only[K,H,abs_nonneg (a-a'),abs_nonneg (δ-δ')]

def gridOsc (B tr tc er ec u v tr' tc' er' ec' u' v':ℝ):ℝ:=
  |tr-tr'|+|tc-tc'|+|er-er'|+|ec-ec'|+(1+B)*(2*(|u-u'|+|v-v'|))

theorem all_grid_offset_change {I:Type*}(t:I→ℝ){B:ℝ}(bp:0≤B)(ht:∀i,|t i|≤B)
    (tr tc er ec u v tr' tc' er' ec' u' v':ℝ)(j:Bool×Option I):
    |limitGridOffset t tr tc er ec u v j-limitGridOffset t tr' tc' er' ec' u' v' j|≤
    gridOsc B tr tc er ec u v tr' tc' er' ec' u' v':=by
  have move(a b c d:ℝ):|2*(a-b)-2*(c-d)|≤2*(|a-c|+|b-d|):=by
    rw [show 2*(a-b)-2*(c-d)=2*((a-c)-(b-d)) by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
  rcases j with ⟨s,j⟩
  have q:0≤1+B:=by linarith
  cases s
  · have K:=one_mark_change t bp ht tr er (2*(u-v)) tr' er' (2*(u'-v')) j
    have H:=mul_le_mul_of_nonneg_left (move u v u' v') q
    change |markOffset t tr er _ j-markOffset t tr' er' _ j|≤_
    unfold gridOsc
    linarith only[K,H,abs_nonneg (tc-tc'),abs_nonneg (ec-ec')]
  · have K:=one_mark_change t bp ht tc ec (2*(v-u)) tc' ec' (2*(v'-u')) j
    have H:=mul_le_mul_of_nonneg_left (move v u v' u') q
    rw [add_comm |v-v'| |u-u'|] at H
    change |markOffset t tc ec _ j-markOffset t tc' ec' _ j|≤_
    unfold gridOsc
    linarith only[K,H,abs_nonneg (tr-tr'),abs_nonneg (er-er')]
#print axioms all_grid_offset_change
end KiwiLean.R007.BlockFourier.MacroBridge
