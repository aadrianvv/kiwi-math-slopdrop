import KiwiLean.R404.Dec26RealFamilyLayout
import KiwiLean.R404.Dec26UniformChartCount
import KiwiLean.R404.Dec26UniformContourBudget
/-! There is a FIXED macroscopic bound for the actual chart count,
hence the regular and exceptional charges are uniformly summable as
the boundary mesh is refined, even if the anchors touch opposing walls. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam Filter
open scoped Classical Topology
noncomputable section

noncomputable instance familyFintype (D P Q:Rect)(B f t:ℕ):Fintype (familyIndex D P Q B f t):=
  halfFinite .. 
theorem family_count (D P Q:Rect)(B f t:ℕ):
    Fintype.card (familyIndex D P Q B f t)≤maxRooms (coarseRows B f):=
  uniform_chart_count _ _ _ _

theorem family_inhabited {D P Q:Rect}{B f t:ℕ}(bd:coordBound D B)(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    (coarse:50≤f)(tp:2≤t):Nonempty (familyIndex D P Q B f t):=by
  let s:=baseMag f t
  let m:=t^9
  let ds:=Frame.scaleRect D s
  have pm:0<m:=pow_pos (by omega:0<t) _
  let L:=real_family_layout bd dx dy vp vq pin qin off coarse tp (by decide:2≤2)
  have xc:realTip D P f t∈ds.sites:=(site_scaled ds (by decide:0<2) _).mp L.anchor.1.2
  have yc:realTip D Q f t∈ds.sites:=(site_scaled ds (by decide:0<2) _).mp L.anchor.2.2
  have dsBound:=coord_scaled D B s bd
  have top:ds.xhi≤((B*s:ℕ):ℤ):=dsBound.2.1
  have tw:0<(m:ℤ):=by exact_mod_cast pm
  have enough:((B*s:ℕ):ℤ)+6*m<(2*coarseRows B f+1:ℤ)*m:=by
    have le:(2*(B:ℤ)*f+6)<2*(2*(B:ℤ)*f+20)+1:=by nlinarith [mul_nonneg (Int.natCast_nonneg B) (Int.natCast_nonneg f)]
    have aa:=mul_lt_mul_of_pos_right le tw
    dsimp only [s,baseMag,coarseRows,m] at aa ⊢
    push_cast at aa ⊢
    linarith only [aa]
  apply outer_chart _ _
  · exact lt_of_le_of_lt (add_le_add (xc.2.1.trans top) le_rfl) enough
  exact lt_of_le_of_lt (add_le_add (yc.2.1.trans top) le_rfl) enough

theorem true_budget_ev {K C ξ:ℝ}(kp:0≤K)(cp:0≤C)(xp:0<ξ)
    (D P Q:Rect)(B f:ℕ){ε:ℝ}(ep:0<ε):
    ∀ᶠ t:ℕ in atTop,∀n:ℕ,2≤n →
       (((Fintype.card (familyIndex D P Q B f t))^2*(4*(8*t^9+1)):ℕ):ℝ)*
         (K*(regularRatio n t)^(5/4:ℝ))+
       (((Fintype.card (familyIndex D P Q B f t))*8:ℕ):ℝ)*(C*(cornerRatio n t)^ξ)<ε:=by
  let M:ℝ:=maxRooms (coarseRows B f)
  have Mp:0≤M:=Nat.cast_nonneg _
  have small:=uniform_vanishing_budget (A:=M^2*4*K) (B:=M*8*C) (ξ:=ξ) (by positivity) (by positivity) xp ep
  filter_upwards [small] with t hs n np
  let cnt:ℝ:=Fintype.card (familyIndex D P Q B f t)
  have cn:0≤cnt:=Nat.cast_nonneg _
  have cm:cnt≤M:=Nat.cast_le.mpr (family_count D P Q B f t)
  have rp:0≤(regularRatio n t)^(5/4:ℝ):=Real.rpow_nonneg (by unfold regularRatio;positivity) _
  have op:0≤(cornerRatio n t)^ξ:=Real.rpow_nonneg (by unfold cornerRatio;positivity) _
  apply lt_of_le_of_lt _ (hs n np)
  unfold combinedBudget
  push_cast
  change cnt^2*(4*((8:ℝ)*(t:ℝ)^9+1))*(K*regularRatio n t^(5/4:ℝ))+
    cnt*8*(C*cornerRatio n t^ξ)≤_
  have reg:cnt^2≤M^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr cm) (add_nonneg Mp cn)]
  calc _≤M^2*(4*((8:ℝ)*(t:ℝ)^9+1))*(K*regularRatio n t^(5/4:ℝ))+M*8*(C*cornerRatio n t^ξ):=by gcongr
       _=_:=by ring

#print axioms true_budget_ev
#print axioms family_inhabited
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
