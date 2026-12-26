import KiwiLean.R007.EndCapRawSplit
import KiwiLean.R007.WhiteCutSupport
import KiwiLean.R007.WhiteSheetProduct
import KiwiLean.R007.EndCapRawEnvelope
/-! Product disintegration on the TWO complete end noise packets jointly
versus the remaining central noise. Each cap's single scalar export is
included to keep all reconstruction identities measurable and explicit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def capSupport (T r:ℝ):Set ℝ:=Ioc 0 r∪Ioc (T-r) T
def capArgs {κ:Type} (T r:ℝ) (u:κ→Driving):κ⊕Bool→Driving:=
  Sum.elim u (fun b=>if b then packetLoad (T-r) T (T-r) else packetLoad 0 r r)

theorem cap_joint_law {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T r:ℝ) (t:ι→ℝ) (u:κ→Driving) (hu:∀i,sheetSupported (capSupport T r) (u i)):
    let L:=sheetRead J (capArgs T r u)
    let R:=sheetRead J (fun i=>packetLoad r (T-r) (t i))
    P.map (fun w=>(L w,R w))=(P.map L).prod (P.map R) := by
  intro L R
  have sup(i:κ⊕Bool):sheetSupported (capSupport T r) (capArgs T r u i):=by
    rcases i with c|b
    · exact hu c
    · cases b with
      | false =>
        filter_upwards [restricted_support _ measurableSet_Ioc r] with x h q
        exact h (fun z=>q (Or.inl z))
      | true =>
        filter_upwards [restricted_support _ measurableSet_Ioc (T-r)] with x h q
        exact h (fun z=>q (Or.inr z))
  have dj:Disjoint (capSupport T r) (Ioc r (T-r)):=by
    apply Set.disjoint_left.mpr
    rintro x (g|g) h
    · exact h.1.not_ge g.2
    · exact g.1.not_ge h.2
  have K : IndepFun L R P := eval_indep law (capArgs T r u) (fun i=>packetLoad r (T-r) (t i))
    (fun i j=>disjoint_sheet_inner (sup i) (restricted_support _ measurableSet_Ioc (t j)) dj)
  exact K.map_prod_eq_prod_map_map (Measurable.of_eval (fun _=>eval_meas J _)).aemeasurable
    (Measurable.of_eval (fun _=>eval_meas J _)).aemeasurable

theorem cap_coordinates_ae {Ω κ:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u:κ→Driving)
    {r t T:ℝ} (hr:0≤r) (left:r≤t) (right:t≤T-r):
    (fun w=>capPredict T r t (sheetRead J (capArgs T r u) w) + J (packetLoad r (T-r) t) w)
       =ᵐ[P] ⇑(J (interior T t)) := by
  let L:=packetLoad 0 r r;let R:=packetLoad (T-r) T (T-r);let M:=packetLoad r (T-r) t
  let a:=exp (-(t-r)/2);let b:=exp (-((T-r)-t)/2)
  rw [two_cap_center_split hr left right,map_add,map_add,map_smul,map_smul]
  filter_upwards [Lp.coeFn_add (a • (J L)+b • (J R)) (J M),
    Lp.coeFn_add (a • (J L)) (b • (J R)),Lp.coeFn_smul a (J L),Lp.coeFn_smul b (J R)] with w hm h hL hR
  change a*(J L w)+b*(J R w)+(J M w)=(a • (J L)+b • (J R)+J M) w
  rw [hm];change _=(a • (J L)+b • (J R)) w+J M w
  rw [h];change _=(a • J L) w+(b • J R) w+J M w
  rw [hL,hR];rfl
#print axioms cap_joint_law
#print axioms cap_coordinates_ae
end KiwiLean.R007.Gaussian
