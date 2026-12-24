import KiwiLean.R404.Dec23FarPairMass
/-! An arm-span guard and an exterior guard are also only ordinary pair
connections. The true infinite component cannot create a finite counted
root. This gives a sitewise comparison with a pair-only observable. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def rootGuard (U:Set Site)(z:Site)(inner outer:Set Site):Prop:=
  hitsPiece U z inner ∧ ¬hitsPiece U z outer

def pairGuard (U A inner outer:Set Site):Prop:=
  terminalPair U A inner ∧ ¬terminalPair U A outer

theorem clean_guard_pair_iff {frame A B O:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{s t:ℕ}{r:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)(buf:cellBuffer frame z r)
    {G:Prop}(gate:(v∈siteArmFlag critical r z→G) ∧ (G→v∈siteArmFlag critical (r/2) z))
    (clean:cleanArmSite p r s t v z)(self:z∈A)(tiny:A⊆boxAround z (s-1))
    (farB:∀a∈A,∀b∈B,2*r≤dist (equilateral a) (equilateral b))
    (farO:∀a∈A,∀b∈O,2*r≤dist (equilateral a) (equilateral b)):
    (G ∧ pairGuard (thresholdBoard frame p v) A B O) ↔ rootGuard (thresholdBoard frame p v) z B O:=by
  have P:=clean_root_pair_iff sp st room buf gate clean self tiny farB
  have T:=clean_root_pair_iff sp st room buf gate clean self tiny farO
  exact ⟨fun ⟨g,b,o⟩=>⟨P.mp ⟨g,b⟩,fun h=>o (T.mpr h).2⟩,
    fun ⟨b,o⟩=>⟨(P.mpr b).1,(P.mpr b).2,fun h=>o (T.mp ⟨(P.mpr b).1,h⟩)⟩⟩

private theorem unit_gap {a b:ℝ}(a0:0≤a)(a1:a≤1)(b0:0≤b)(b1:b≤1):|a-b|≤1:=
  abs_le.mpr ⟨by linarith only [a0,b1],by linarith only [a1,b0]⟩

theorem paired_root_probe (W:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:Finset ι)(B O:Set Site)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{s t:ℕ}{r k L:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀y∈W,cellBuffer frame y r)(self:∀y∈W,y∈Q (idx y))
    (small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (zw:z∈W)(k0:0≤k)(L0:0≤L)(φ:ℝ→ℝ)(unit:∀a,0≤φ a ∧ φ a≤1)
    (lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (farB:∀a∈Q (idx z),∀b∈B,2*r≤dist (equilateral a) (equilateral b))
    (farO:∀a∈Q (idx z),∀b∈O,2*r≤dist (equilateral a) (equilateral b))
    (sep:∀j∈far,∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b)):
    let U:=thresholdBoard frame p v
    let m:=((W.filter (fun y=>y∈sitePiece U z)).card:ℝ)
    let proxy:=cellSignatureMass W idx G (farPairSignature U (Q (idx z)) Q far)
    let localMass:=((W.filter (fun y=>idx y∉far ∧ y∈sitePiece U z)).card:ℝ)
    let e:=occupationError W p r s t v
    |(if rootGuard U z B O then φ (k*m) else 0)-
      (if G z ∧ pairGuard U (Q (idx z)) B O then φ (k*proxy) else 0)|≤
      (if cleanArmSite p r s t v z then 0 else 1)+
      (if rootGuard U z B O then min 1 (L*k*e) else 0)+L*k*localMass:=by
  intro U m proxy localMass e
  have ell:0≤L*k:=mul_nonneg L0 k0
  have loc:0≤L*k*localMass:=mul_nonneg ell (Nat.cast_nonneg _)
  have ep:0≤e:=by
    change 0≤occupationError W p r s t v
    unfold occupationError flippedSiteCount crowdedSiteCount
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _)
      (Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _))
      (Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _)
  have inner:0≤min 1 (L*k*e):=le_min zero_le_one (mul_nonneg ell ep)
  by_cases clean:cleanArmSite p r s t v z
  · have eq:=clean_guard_pair_iff sp st room (buf z zw) (gate z zw) clean (self z zw) (small z zw) farB farO
    rw [ite_eq_left clean,zero_add]
    by_cases active:rootGuard U z B O
    · rw [ite_eq_left active,ite_eq_left (eq.mpr active),ite_eq_left active]
      have yes:G z:=(eq.mpr active).1
      obtain ⟨b,path,inB⟩:=active.1
      have large:pieceSpans U z (2*r):=⟨z,Walk.refl path.1,b,path,farB z (self z zw) b inB⟩
      have H:=counted_anchor_pair_mass W idx Q G far sp st room buf self small gate zw clean yes large sep
      change |m-proxy|≤e+localMass at H
      rcases le_total 1 (L*k*e) with big|small'
      · rw [min_eq_left big]
        exact (unit_gap (unit _).1 (unit _).2 (unit _).1 (unit _).2).trans (le_add_of_nonneg_right loc)
      · rw [min_eq_right small']
        have h:=lip (k*m) (k*proxy)
        rw [←mul_sub,abs_mul,abs_of_nonneg k0,←mul_assoc] at h
        exact h.trans ((mul_le_mul_of_nonneg_left H ell).trans_eq (mul_add ..))
    · have off:¬(G z ∧ pairGuard U (Q (idx z)) B O):=fun g=>active (eq.mp g)
      simp only [ite_eq_right active,ite_eq_right off,sub_self,abs_zero,zero_add];exact loc
  · rw [ite_eq_right clean]
    have I:0≤(if rootGuard U z B O then min 1 (L*k*e) else 0):=by split <;> first | exact inner | exact le_rfl
    have H (q:Prop) [Decidable q] (x:ℝ) (hx:0≤x ∧ x≤1) :
        0≤(if q then x else 0) ∧ (if q then x else 0)≤1:=by
      split <;> first | exact hx | exact ⟨le_rfl,zero_le_one⟩
    exact (unit_gap (H _ _ (unit _)).1 (H _ _ (unit _)).2 (H _ _ (unit _)).1 (H _ _ (unit _)).2).trans (by linarith only [I,loc])

#print axioms clean_guard_pair_iff
#print axioms paired_root_probe
end KiwiLean.R404.Triangular.RecordCross
end
