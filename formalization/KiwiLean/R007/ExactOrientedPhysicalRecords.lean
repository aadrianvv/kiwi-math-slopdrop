import KiwiLean.R007.ExactIsoShapeCoordinates
/-! Correct row and reverse-column signs under two area pins.
The two shape contributions add up to the exact shared Gaussian
cut (and NOT independent Gaussian row and column processes). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
def orientedPart (shape cut:Bool)(F:C(ℝ,ℝ)):WingProfile:=
  if cut then (0,if shape then F else -F) else (if shape then -F else F,0)

theorem oriented_sum {a b:ℝ}(p:0<a)(h:a≤b)(cut:Bool)(F:C(ℝ,ℝ)):
    asWingLoads p h false (orientedPart false cut F)+asWingLoads p h true (orientedPart true cut F)=
     criterion p h cut F F.continuous:=by
  let W:=wingCM p h
  have E(s:Bool)(K:WingProfile):asWingLoads p h s K=pairLoad s (W K.1) (W K.2):=rfl
  cases cut
  · change asWingLoads p h false (F,0)+asWingLoads p h true (-F,0)=wingRow (W F)
    rw [E,E];simp only [map_zero,map_neg]
    apply (WithLp.ext_iff 2).mpr;funext i
    refine Fin.cases ?_ (fun u=>Fin.cases ?_ (fun v=>Fin.cases ?_ (fun w=>Fin.cases ?_ (fun q=>Fin.elim0 q) w) v) u) i <;>
      first | exact zero_add _ | exact add_zero _
  · change asWingLoads p h false (0,-F)+asWingLoads p h true (0,F)=wingCol (W F)
    rw [E,E];simp only [map_zero,map_neg]
    apply (WithLp.ext_iff 2).mpr;funext i
    refine Fin.cases ?_ (fun u=>Fin.cases ?_ (fun v=>Fin.cases ?_ (fun w=>Fin.cases ?_ (fun q=>Fin.elim0 q) w) v) u) i <;>
      first | exact zero_add _ | exact add_zero _

variable {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem oriented_shared_read {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 μ)
    {j:ℕ}(s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(z:Bool→ℝ)(offset:Fin j→ℝ):
    let A:=isoShapeRecord p h J false z (fun i=>orientedPart false (s i) (F i))
    let B:=isoShapeRecord p h J true z (fun i=>orientedPart true (s i) (F i))
    let S:=fun i=>criterion p h (s i) (F i) (F i).continuous
    ∀ᵐ w ∂μ,∀i,A w i+B w i+offset i=pinnedTest J (truePin p h) S z offset w i:=by
  intro A B S
  apply ae_all_iff.mpr;intro i
  let X:=asWingLoads p h false (orientedPart false (s i) (F i));let Y:=asWingLoads p h true (orientedPart true (s i) (F i))
  let G:=truePin p h;let P:=pinnedMap G;let D:=pinValue G z
  have eq:S i=X+Y:=(oriented_sum p h (s i) (F i)).symm
  have E:⇑(J (P (X+Y)))=ᵐ[μ](fun w=>J (P X) w+J (P Y) w):=by simp only[map_add]; exact Lp.coeFn_add ..
  filter_upwards [E] with w hw
  change (J (P X) w+D X)+(J (P Y) w+D Y)+offset i=J (P (S i)) w+(offset i+pinShift G z (S i))
  rw [←pinValue_apply G z (S i),eq,hw]
  change _= _+(offset i+D (X+Y))
  rw[map_add];ring

#print axioms oriented_shared_read
end KiwiLean.R007.BlockFourier.MacroBridge



