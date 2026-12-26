import KiwiLean.R007.RetainedTrueCellSeam
import KiwiLean.R007.PhysicalSeamEvaluation
import KiwiLean.R007.OrdinarySeamScale
import KiwiLean.R007.OrdinaryIntegerEscape
import Mathlib.Analysis.PSeries
/-! Genuine continuum interpolation costs O_p(w^{-p}) TIMES the rare
finite Gaussian survival mass for every horizon, including the final
unit cell. Countably many monitored points, without any union bound in
the number of probes or surviving time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology

theorem simple_seam_bill {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    (m p:ℕ)(pp:1<p)(Bad:Set Ω)(E:ℕ→Set Ω){Z:ℝ}(zp:0≤Z)
    (sub:Bad≤ᵐ[ν] ⋃k∈Finset.Icc 1 m,E k)
    (price:∀k∈Finset.Icc 1 m,ν.real (E k)≤Z*(1/(k:ℝ)^p)):
    ν.real Bad≤Z*(∑'k:ℕ,1/(k:ℝ)^p):=by
  apply (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum price).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((Real.summable_one_div_nat_pow.mpr pp).sum_le_tsum _ (fun k _=>by positivity)) zp

theorem physical_queried_seam_bill {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (b:ℝ)(p:ℕ)(bp:0<b)(b1:b<1)(bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1)(pp:1<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(_time:1≤log ((m:ℝ)+1)) {ι ι':Type}[Countable ι][Countable ι']
      (t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      (query:ι'→ℝ){η w:ℝ},0≤η→η≤1/2→0<w→
    let T:=log ((m:ℝ)+1)
    let A:={z|∀i,J (physicalLoad T (t i)) z≤h i}
    let U:=fun y z=>J (physicalLoad T (log y)) z
    (P.restrict A).real (queriedInterpolationBad m η w U (Set.range query))≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=retained_true_cell_seam law
  let c:=(1-b)/sqrt 2
  have cp:0<c:=div_pos (sub_pos.mpr b1) (by positivity)
  let N:=3*KiwiLean.P4b.Dyadic.moment (2*p)/(1-2*b^(2*p))
  let Zp:=∑'n:ℕ,1/(n:ℝ)^p
  have z0:0≤Zp:=tsum_nonneg (fun _=>by positivity)
  refine ⟨C*(sqrt N/c^p)*Zp,by positivity,?_⟩
  intro m time ι ι' _ _ t h times levels query η w en eh wp T A U
  classical
  choose B BM BC BR BT using (fun k:ℕ=>fun hk:0<k=>S k hk)
  let E:=fun k:ℕ=>if K:0<k then {z|∃y∈Icc (0:ℝ) 1,w*k/sqrt 2<abs (B k K y z)} else ∅
  have Epos(k:ℕ)(kp:0<k):E k={z|∃y∈Icc (0:ℝ) 1,w*k/sqrt 2<abs (B k kp y z)}:=by
    dsimp only [E]
    split
    · rfl
    · rename_i h;exact False.elim (h kp)
  let G:=P.real A*C*(sqrt N/c^p)/w^p
  have non:0≤G:=by dsimp only [G];positivity
  have incl:queriedInterpolationBad m η w U (Set.range query)≤ᵐ[P.restrict A] ⋃k∈Finset.Icc 1 m,E k:=by
    let V k j (z:Ω):Prop:=∀(K:0<k)(_km:k≤m)(_r:query j∈Icc (k:ℝ) ((k:ℝ)+1)),
      sqrt (query j)*U (query j) z-(((k:ℝ)+1-query j)*(sqrt (k:ℝ)*U (k:ℝ) z)
        +(query j-k)*(sqrt ((k:ℝ)+1)*U ((k:ℝ)+1) z))=(sqrt 2/k)*B k K (query j-k) z
    have H(k:ℕ)(j:ι'):∀ᵐz ∂P,V k j z:=by
      by_cases good:0<k ∧ k≤m ∧ query j∈Icc (k:ℝ) ((k:ℝ)+1)
      · obtain ⟨a,e,f⟩:=good
        filter_upwards [physical_seam_evaluation J a e (B k a) (BR k a) f] with z eq
        exact fun _ _ _=>eq
      · exact Eventually.of_forall (fun _ hn hm hl=>False.elim (good ⟨hn,hm,hl⟩))
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr (fun k=>ae_all_iff.mpr (H k)))] with z hz
    rintro ⟨k,K,km,y,iy,⟨j,rfl⟩,bad⟩
    change sqrt (query j)*w*exp _ < _ at bad
    have eq:=hz k j K km iy
    simp only [←mul_assoc] at eq
    rw [eq,abs_mul,abs_of_nonneg (by positivity:0≤sqrt 2/(k:ℝ))] at bad
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨mem_Icc.mpr ⟨K,km⟩,?_⟩⟩
    rw [Epos k K]
    refine ⟨query j-k,⟨sub_nonneg.mpr iy.1,by linarith only [iy.2]⟩,?_⟩
    exact bad_seam_forces_excursion T η w (query j) _ k K en eh wp.le
      ((show (1:ℝ)≤k by exact_mod_cast K).trans iy.1) bad
  have cost(k:ℕ)(hk:k∈Finset.Icc 1 m):(P.restrict A).real (E k)≤G*(1/(k:ℝ)^p):=by
    obtain ⟨K,km⟩:=Finset.mem_Icc.mp hk
    have kr:0<(k:ℝ):=by exact_mod_cast K
    have tend:log ((k:ℝ)+1)≤T:=log_le_log (by positivity) (by linarith only [show (k:ℝ)≤m by exact_mod_cast km])
    have H:=BT k K t h time tend times levels b (2*p) bp b1 bs bpw (c*(w*k)) (by positivity)
    have R:c*(w*k)/(1-b)=w*k/sqrt 2:=by dsimp only [c];field_simp [(sub_pos.mpr b1).ne']
    change (P.restrict A).real {z|∃y∈Icc (0:ℝ) 1,c*(w*k)/(1-b)<abs (B k K y z)}≤
       P.real A*C*sqrt (N/(c*(w*k))^(2*p)) at H
    rw [R] at H
    rw [Epos k K]
    refine H.trans_eq ?_
    have pd:0≤(c*(w*k))^p:=by positivity
    rw [show (c*(w*k))^(2*p)=((c*(w*k))^p)^2 by rw [←pow_mul,Nat.mul_comm],
        sqrt_div' N (sq_nonneg _),sqrt_sq pd]
    dsimp only [G];simp only [mul_pow];ring
  exact (simple_seam_bill _ m p pp _ E non incl cost).trans_eq (by dsimp only [G,Zp];ring)
#print axioms physical_queried_seam_bill
end KiwiLean.R007.Gaussian
