import KiwiLean.R007.GlobalRotatedExperiment
import KiwiLean.R007.PermanentMarkedWing
import KiwiLean.R007.LocalUniformSampler
/-! An actual common sampler for the entrance and the exit.  Early packets
use a permanently fixed artificial temperature, late packets the true
temperature. The singleton can be selected completely independent of
the monitored white sheet. Every output is subsequently rounded at the
TRUE Boltzmann temperature, so all integer marginals, and their full
joint ordinary product, are exact. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033 KiwiLean.P4a.Isonormal
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem fresh_exp_vector_exists (n:ℕ):∃e:unitInterval→(Fin n→ℝ),
    MeasurePreserving e volume (expNoise n):=by
  let K:Kernel Unit (Fin n→ℝ):=Kernel.const Unit (expNoise n)
  have _ : IsMarkovKernel K:=by dsimp only [K];infer_instance
  obtain ⟨f,m,H⟩:=K.exists_measurable_map_eq_unitInterval
  refine ⟨f (),m.comp (measurable_prodMk_left (x:=())),?_⟩
  have P:=H ()
  simpa only [K,Kernel.const_apply] using P

def freshExpVector (n:ℕ):unitInterval→(Fin n→ℝ):=Classical.choose (fresh_exp_vector_exists n)
theorem fresh_exp_vector_law (n:ℕ):MeasurePreserving (freshExpVector n) volume (expNoise n):=
  Classical.choose_spec (fresh_exp_vector_exists n)

def markedSeed (n:ℕ)(np:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):
    (Fin n→ℝ)→unitInterval→((Fin n→ℝ)×ℝ):=Classical.choose (permanent_marked_wing n np h hp cap)
def seedValues (free:Bool)(n:ℕ)(np:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1)
    (g:Fin n→ℝ)(u:unitInterval):Fin n→ℝ:=if free then freshExpVector n u else (markedSeed n np h hp cap g u).1

theorem seed_values_exp_law (free:Bool){n:ℕ}(np:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):
    let G:=normalCells (windowVars h hp) n
    MeasurePreserving (Function.uncurry (seedValues free n np h hp cap)) (G.prod (volume:Measure unitInterval))
      (expNoise n):=by
  intro G
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  cases free with
  | true=>exact (fresh_exp_vector_law n).comp measurePreserving_snd
  | false=>exact ((Classical.choose_spec (permanent_marked_wing n np h hp cap)).2 G id (MeasurePreserving.id G)).1

def roundedSeedValues (free:Bool){n:ℕ}(np:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1)
    (a:ℕ→ℝ)(g:Fin n→ℝ)(u:unitInterval)(i:Fin n):ℕ:=
  rounded (a i.val) (seedValues free n np h hp cap g u i)

theorem rotated_true_from_fixed_seed {Ω B:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [Fintype B](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L n:B→ℕ)(np:∀b,0<n b)(h:B→ℕ→ℝ)(hp:∀b i,0<h b i)(cap:∀b i,i<n b→h b i≤1)
    (a:B→ℕ→ℝ)(ap:∀b i,0<a b i)(free:B→Bool)
    (disj:Function.Injective (fun j:Σ b,Fin (n b)=>L j.1+j.2.val))
    (gain:(b:B)→Fin (n b)→ℝ)(g0:∀b i,0≤gain b i)(g1:∀b i,gain b i≤1):
    let white:=fun w b (i:Fin (n b))=>J (logDyadicLoad (L b) i.val (h b)) w
    let U:Measure unitInterval:=volume
    let draw:=fun b=>roundedSeedValues (free b) (np b) (h b) (hp b) (cap b) (a b)
    let H:=fun b=>blockLaw (windowRates (n:=n b) (a b) (ap b))
    MeasurePreserving
      (fun z:((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)=>fun b=>
        let v:=realWingChannels (gain b) ((white z.1.1.1 b,white z.1.1.2 b),white z.1.2 b)
        (draw b v.1 (z.2 b).1,draw b v.2 (z.2 b).2))
      (((P.prod P).prod P).prod (Measure.pi fun _:B=>U.prod U))
      (Measure.pi fun b=>(H b).prod (H b)):=by
  intro white U draw H
  let _ (b:B):IsProbabilityMeasure (H b):=by dsimp only [H,blockLaw];infer_instance
  apply rotated_gibbs_product J law L n h hp disj gain g0 g1 draw H
  intro b
  have RR:MeasurePreserving (fun z:Fin (n b)→ℝ=>fun i=>rounded (a b i.val) (z i))
      (expNoise (n b)) (H b):=
    ⟨Measurable.of_eval (fun i=>(measurable_rounded _).comp (measurable_pi_apply i)),
     joint_rounded_law (fun i:Fin (n b)=>a b i.val) (fun i=>ap b i.val)⟩
  exact RR.comp (seed_values_exp_law (free b) (np b) (h b) (hp b) (cap b))
#print axioms fresh_exp_vector_law
#print axioms rotated_true_from_fixed_seed
end KiwiLean.R007.BlockApprox
