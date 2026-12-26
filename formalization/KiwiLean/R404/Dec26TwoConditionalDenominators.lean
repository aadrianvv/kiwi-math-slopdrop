import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! If the event conditioned on and the tested outcome are both changed
on the same bad sample set, one does NOT pay two errors. The sharp
absolute error is the common bad mass divided by the LARGER of the
two conditioning masses. Only the two tested outcomes need measurability. -/
namespace KiwiLean.R404.ConditionalPair
open Set MeasureTheory
noncomputable section

private theorem larger_ratio {a b x y e:ℝ}(pa:0<a)(pb:0<b)(order:b≤a)
    (yn:0≤y)(yr:y≤b)(hit:x-y≤e)(miss:(a-x)-(b-y)≤e):
    |x/a-y/b|≤e/a:=by
  have oneWay (u v:ℝ)(vn:0≤v)(h:u-v≤e):u/a-v/b≤e/a:=by
    calc u/a-v/b≤u/a-v/a:=
          sub_le_sub_left (div_le_div_of_nonneg_left vn pb order) _
         _=(u-v)/a:=(sub_div ..).symm
         _≤e/a:=div_le_div_of_nonneg_right h pa.le
  apply abs_sub_le_iff.mpr
  refine ⟨oneWay _ _ yn hit,?_⟩
  have turn: y/b-x/a=(a-x)/a-(b-y)/b:=by rw [sub_div,sub_div,div_self pa.ne',div_self pb.ne'];ring
  rw [turn]
  exact oneWay _ _ (sub_nonneg.mpr yr) miss

theorem two_normalizers {a b x y e:ℝ}(pa:0<a)(pb:0<b)(xn:0≤x)(xr:x≤a)
    (yn:0≤y)(yr:y≤b)(hit:|x-y|≤e)(miss:|(a-x)-(b-y)|≤e):
    |x/a-y/b|≤e/max a b:=by
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    exact larger_ratio pa pb h yn yr (abs_sub_le_iff.mp hit).1 (abs_sub_le_iff.mp miss).1
  rw [max_eq_right h,abs_sub_comm]
  exact larger_ratio pb pa h xn xr (abs_sub_le_iff.mp hit).2 (abs_sub_le_iff.mp miss).2

theorem changing_condition_replacement {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {A B H G E:Set Ω}(ap:0<μ.real A)(bp:0<μ.real B)(hm:MeasurableSet H)(gm:MeasurableSet G)
    (same:∀ω,ω∉E → (ω∈A↔ω∈B) ∧ (ω∈A → (ω∈H↔ω∈G))):
    |μ.real (A∩H)/μ.real A-μ.real (B∩G)/μ.real B|≤μ.real E/max (μ.real A) (μ.real B):=by
  have sub (S T:Set Ω)(take:∀ω,ω∈S → ω∉E → ω∈T):μ.real S-μ.real T≤μ.real E:=by
    apply sub_le_iff_le_add'.mpr
    apply (measureReal_mono (s₂:=T∪E) _).trans (measureReal_union_le ..)
    intro ω h
    by_cases bad:ω∈E
    · exact Or.inr bad
    exact Or.inl (take ω h bad)
  have hits:|μ.real (A∩H)-μ.real (B∩G)|≤μ.real E:=by
    apply abs_sub_le_iff.mpr
    constructor
    · exact sub _ _ (fun ω x good=>⟨((same ω good).1).mp x.1,((same ω good).2 x.1).mp x.2⟩)
    exact sub _ _ (fun ω x good=>by
      have a:=((same ω good).1).mpr x.1
      exact ⟨a,((same ω good).2 a).mpr x.2⟩)
  have miss:|μ.real (A\H)-μ.real (B\G)|≤μ.real E:=by
    apply abs_sub_le_iff.mpr
    constructor
    · exact sub _ _ (fun ω x good=>⟨((same ω good).1).mp x.1,fun z=>x.2 (((same ω good).2 x.1).mpr z)⟩)
    exact sub _ _ (fun ω x good=>by
      have a:=((same ω good).1).mpr x.1
      exact ⟨a,fun z=>x.2 (((same ω good).2 a).mp z)⟩)
  have hpart:=measureReal_inter_add_sdiff (μ:=μ) (s:=A) hm
  have gpart:=measureReal_inter_add_sdiff (μ:=μ) (s:=B) gm
  have ha:μ.real A-μ.real (A∩H)=μ.real (A\H):=by linarith
  have gb:μ.real B-μ.real (B∩G)=μ.real (B\G):=by linarith
  exact two_normalizers ap bp measureReal_nonneg (measureReal_mono inter_subset_left)
     measureReal_nonneg (measureReal_mono inter_subset_left) hits (by rwa [ha,gb])

#print axioms changing_condition_replacement
end
end KiwiLean.R404.ConditionalPair
