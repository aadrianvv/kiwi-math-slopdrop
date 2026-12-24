import KiwiLean.R007.FiniteBlockPrice
import KiwiLean.P4a.WindowGrid
/-! Genuine continuum near-contact on a *moving* unit interval, conditional on
survival of the whole finite Gaussian window against an arbitrary continuous
nonnegative wall. The small-band estimate is relative, even for rare survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
private theorem wall_grid {Ω:Type} (U:ℝ→Ω→ℝ) (b:ℝ→ℝ) (hc:∀w,Continuous (fun x=>U x w))
    (hb:Continuous b) {l:ℝ} (hl:0≤l) (s d:ℝ) (w:Ω):
    (∀q:ℚ,U (s+grid l q) w≤b (s+grid l q)+d) ↔
      ∀x∈Icc 0 l,U (s+x) w≤b (s+x)+d := by
  let f:=fun x=>s+x
  have cf:Continuous f:=continuous_const.add continuous_id
  exact (by simpa only [sub_nonpos] using grid_test hl
    (Y:=fun x=>U (s+x) w-(b (s+x)+d)) (((hc w).comp cf).sub ((hb.comp cf).add continuous_const)))

theorem finite_continuous_unit_contact {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ c:ℝ,0≤c ∧ ∀ {s T:ℝ},0≤s→s+1≤T→∀ (U:ℝ→Ω→ℝ) (b:ℝ→ℝ),
    (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
    (∀t∈Icc 0 T,⇑(J (interior T t))=ᵐ[P] U t)→Continuous b→(∀t∈Icc s (s+1),0≤b t)→
    ∀ ε:ℝ,0<ε→ε≤1/2→
    let A:={w|∀t∈Icc 0 T,U t w≤b t}
    P.real (A ∩ {w|∃x∈Icc 0 1,b (s+x)-ε≤U (s+x) w})≤c*ε*P.real A := by
  obtain ⟨c,cp,price⟩:=finite_interval_block_cost law
  refine ⟨2*c,mul_nonneg (by norm_num) cp,?_⟩
  intro s T hs ht U b m hc eq hb hp ε ep el A
  have T0:0≤T:=by linarith
  let G:Set Ω:={w|∀q:ℚ,J (interior T (grid T q)) w≤b (grid T q)}
  let B:=fun d:ℝ=>{w|∀q:ℚ,J (interior T (s+grid 1 q)) w≤b (s+grid 1 q)+d}
  let H:=fun d:ℝ=>{w|∀x∈Icc 0 1,U (s+x) w≤b (s+x)+d}
  have ins(x:ℝ)(hx:x∈Icc 0 1):s+x∈Icc 0 T:=⟨add_nonneg hs hx.1,(add_le_add_right hx.2 s).trans ht⟩
  have eqA:G=ᵐ[P]A:=by
    filter_upwards [ae_all_iff.mpr (fun q:ℚ=>eq _ (grid_mem T0 q))] with w ew
    apply propext;change (∀q:ℚ,J (interior T (grid T q)) w≤b (grid T q)) ↔ _
    refine (forall_congr' (p:=fun q:ℚ=>J (interior T (grid T q)) w≤b (grid T q))
      (q:=fun q:ℚ=>U (grid T q) w≤b (grid T q)) (fun q=>by rw [ew q])).trans ?_
    simpa only [zero_add,add_zero] using wall_grid U b hc hb T0 0 0 w
  have eqB(d:ℝ):B d=ᵐ[P]H d:=by
    filter_upwards [ae_all_iff.mpr (fun q:ℚ=>eq _ (ins _ (grid_mem (by norm_num) q)))] with w ew
    apply propext;change (∀q:ℚ,J (interior T (s+grid 1 q)) w≤b (s+grid 1 q)+d) ↔ _
    refine (forall_congr' (p:=fun q:ℚ=>J (interior T (s+grid 1 q)) w≤b (s+grid 1 q)+d)
      (q:=fun q:ℚ=>U (s+grid 1 q) w≤b (s+grid 1 q)+d) (fun q=>by rw [ew q])).trans ?_
    exact wall_grid U b hc hb (by norm_num) s d w
  have jm(d:ℝ):P.real (G∩B d)=P.real (A∩H d):=by
    apply congrArg ENNReal.toReal;apply measure_congr;filter_upwards [eqA,eqB d] with w e f;exact congrArg₂ And e f
  have zm:A∩H 0=A:=inter_eq_left.mpr fun w h x hx=>by simpa only [add_zero] using h _ (ins _ hx)
  have dam:= (price hs ht (grid T) (grid 1) (fun q=>b (grid T q)) (fun q=>b (s+grid 1 q))
    (grid_mem (by norm_num)) (fun q=>hp _ ⟨le_add_of_nonneg_right (grid_mem (by norm_num) q).1,
      add_le_add_right (grid_mem (by norm_num) q).2 s⟩)).2 (2*ε) (by linarith) (by linarith)
  change P.real (G∩B 0)-P.real (G∩B (-(2*ε)))≤c*(2*ε)*P.real (G∩B 0) at dam
  rw [jm 0,jm _,zm] at dam
  have mt(l:ℝ)(hl:0≤l)(r d:ℝ):MeasurableSet {w|∀x∈Icc 0 l,U (r+x) w≤b (r+x)+d}:=by
    have e:{w|∀q:ℚ,U (r+grid l q) w≤b (r+grid l q)+d}={w|∀x∈Icc 0 l,U (r+x) w≤b (r+x)+d}:=
      Set.ext (wall_grid U b hc hb hl r d)
    rw [←e];simp only [ofPred_forall];exact MeasurableSet.iInter fun q=>measurableSet_le (m _) measurable_const
  have ma:MeasurableSet A:=by simpa only [A,zero_add,add_zero] using mt T T0 0 0
  have sub:A∩{w|∃x∈Icc 0 1,b (s+x)-ε≤U (s+x) w}⊆A\(A∩H (-(2*ε))):=by
    rintro w ⟨aw,x,hx,near⟩;refine ⟨aw,?_⟩;intro bad
    have sep:=bad.2 x hx;linarith
  apply (measureReal_mono sub (measure_ne_top P _)).trans
  rw [measureReal_sdiff inter_subset_left (ma.inter (mt 1 (by norm_num) _ _)) (measure_ne_top P _)]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using dam
#print axioms finite_continuous_unit_contact
end KiwiLean.R007.Gaussian
