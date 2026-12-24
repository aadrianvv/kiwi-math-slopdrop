# R404 · unconditioned central stability of the literal exact cluster-size distribution

**Scope:** the genuinely varying triangular-site parameter is allowed in the central subwindow `sqrt(n log n) |p_n-1/2| -> 0`. Writing `q_p(n)=P_p(|C(0)|=n)`, for every H≥0 the quotient `|q_{p_n}(n)-q_{1/2}(n)|/(q_{1/2}(n)+n^(-H))` tends to zero. A fully uniform finite-n inequality controls all parameters simultaneously whenever the scaled distance is at most 1/2. Neither GPS, arm exponents, critical tail/mass asymptotics, convergence of any cluster-size law, nor any nonzero critical amplitude are assumed.

**Not the full Stauffer theorem:** this does not assert convergence at criticality, or control the broader n^(-36/91) transition. The additive floor in the denominator is deliberate; without an independent polynomial lower bound for every critical exact atom, it is not an all-n true relative estimate at this width.

**Proof:** the genuine animal decomposition from [the previous strict receipt](R404-true-core-tail-and-animals.md) at commit 84ddad30efb04d1ab526ce8ca022646e2ff427b2 gives weight p^n(1-p)^m, m the actual number of external neighbors and m≤9n. Compare at 1/2 and the two tilts ±t. On |m−n|≤W the weight changes by exp(O(W|2p−1|+n(2p−1)^2)); for the complementary animals the two tilted *probability* laws bound the exceptional mass by 2 exp(20nt²−tW/2). Setting t=(H+1)sqrt(log n/n) and W=80nt yields the uniform claim. Independently kernel checked as formalized; no novelty or priority claim.

## Strict kernel receipt

Log SHA256 36205a46c741420c41c838aae6cb47b16e3909e84cbe344f2c479772c9a48f03. Exact source+object fingerprints included.

```text
START=2026-12-23T04:33:41Z
66c48563a74e60b487904c7ff9922dae480ef35666911fdf5e0832406ad7e815  KiwiLean/R404/Dec23AnimalTransportCheck.lean
'KiwiLean.R404.Triangular.AnimalTilt.log_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalTilt.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.true_cluster_atom_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_size_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.critical_size_flatness' depends on axioms: [propext, Classical.choice, Quot.sound]
WALL=7.967 CPU=7.025+0.864
EXIT=0
END=2026-12-23T04:33:49Z
66c48563a74e60b487904c7ff9922dae480ef35666911fdf5e0832406ad7e815  KiwiLean/R404/Dec23AnimalTransportCheck.lean
6c1e0a31516212b23593e5d6e44701bcf0517f70ca1f19dc2e64a1f4fdaac997  .lake/build/lib/lean/KiwiLean/R404/Dec23AnimalTransportCheck.olean
```

## Reproduction

Use the strict Dec23AnimalInit dependency from the previous receipt, which itself imports the strict real core-tail stage. Run the prior r404-aggregate.py bundler with Dec23AnimalTransportCheck Dec23AnimalTilt Dec23AnimalTransport Dec23AnimalFlatness, then replace the exact import KiwiLean.R404.Dec23AnimalLaw by KiwiLean.R404.Dec23AnimalInit. Run lean -j1 -DwarningAsError=true --error=hasSorry -o <object> <source>, with the original project environment. This only redirects compiled originals to their equally proved facade; it does not introduce additional declarations.

### Dec23AnimalTilt · 5c1b67ec8cc7062bb7d4c2d7f227553db584e64dd6f2fb62865c736f383bc1b7

```lean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Likelihood comparison for an explored n-site animal with m external
boundary sites. The exceptional tails are controlled by two nearby laws,
not by assuming any estimate on boundary fluctuations conditional on size. -/
noncomputable section
open Real
namespace KiwiLean.R404.Triangular.AnimalTilt

def ratio (n m:ℕ) (u:ℝ):ℝ:=(1+u)^n*(1-u)^m

private theorem log1ps {u:ℝ} (hu:|u|≤1/2):u-2*u^2≤log (1+u) ∧ log (1+u)≤u:=by
  obtain ⟨hu₁,hu₂⟩:=abs_le.mp hu
  have p:0<1+u:=by linarith
  constructor
  · have e:1-(1+u)⁻¹=u - u^2/(1+u):=by field_simp;ring
    have low:=Real.one_sub_inv_le_log_of_pos p
    rw [e] at low
    have hdiv:u^2/(1+u)≤2*u^2:=(div_le_iff₀ p).mpr (by nlinarith only [mul_nonneg (sq_nonneg u) (show 0≤1+2*u by linarith)])
    linarith
  · simpa only [add_sub_cancel_left] using (Real.log_le_sub_one_of_pos p)

theorem log_ratio {n m:ℕ}(mn:m≤9*n){u:ℝ}(hu:|u|≤1/2):
    ((n:ℝ)-m)*u-20*(n:ℝ)*u^2 ≤ log (ratio n m u) ∧
    log (ratio n m u)≤((n:ℝ)-m)*u := by
  obtain ⟨uu,uv⟩:=abs_le.mp hu
  have p:0<1+u:=by linarith
  have q:0<1-u:=by linarith
  have h₁:=log1ps hu
  have hnu : |(-u)| ≤ 1/2 := by simpa only [abs_neg] using hu
  have h₂:=log1ps hnu
  rw [←sub_eq_add_neg,neg_sq] at h₂
  rw [ratio,Real.log_mul (pow_pos p n).ne' (pow_pos q m).ne',Real.log_pow,Real.log_pow]
  have mm:(m:ℝ)≤9*(n:ℝ):=by exact_mod_cast mn
  constructor
  · have s:=add_le_add (mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg n)) (mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg m))
    nlinarith only [s,mul_le_mul_of_nonneg_right mm (sq_nonneg u)]
  · have s:=add_le_add (mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg n)) (mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg m))
    linarith

theorem ratio_pos {n m:ℕ}{u:ℝ}(h:|u|≤1/2):0<ratio n m u:=by
  obtain ⟨a,b⟩:=abs_le.mp h
  exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

private theorem compare_log {x y v:ℝ} (xp:0<x) (yp:0<y) (h:log x ≤ v+log y) :
    x≤exp v*y:=by
  simpa only [Real.exp_log xp,Real.exp_add,Real.exp_log yp] using Real.exp_le_exp.mpr h

/-- Animal-by-animal domination by the reference weight and two exceptional
tilted weights. Multiplying by the reference atom and summing gives a law
comparison whose error is exponential in tW, after the n t² cost. -/
theorem envelope {n m:ℕ} (hm:m≤9*n) {u t W:ℝ} (tp:0≤t) (th:t≤1/2) (ut:|u|≤t/2) (W0:0≤W) :
    let E:=exp (20*(n:ℝ)*t^2-t*W/2)
    ratio n m u ≤ exp (W*|u|) + E*(ratio n m t+ratio n m (-t)) ∧
    1 ≤ exp (W*|u|+20*(n:ℝ)*u^2)*ratio n m u + E*(ratio n m t+ratio n m (-t)) := by
  intro E
  let s:ℝ:=(n:ℝ)-(m:ℝ)
  have th':|t|≤1/2:=by rwa [abs_of_nonneg tp]
  have thn:|(-t)|≤1/2:=by rwa [abs_neg]
  have uh:|u|≤1/2:=ut.trans (by linarith)
  have ru:=ratio_pos (n:=n) (m:=m) uh
  have rp:=ratio_pos (n:=n) (m:=m) th'
  have rn:=ratio_pos (n:=n) (m:=m) thn
  have logu:=log_ratio hm uh
  have Ep:0<E:=Real.exp_pos _
  have E0:0≤E*(ratio n m t+ratio n m (-t)):=mul_nonneg Ep.le (add_pos rp rn).le
  have absprod:s*u≤|s| * |u|:=by rw [←abs_mul];exact le_abs_self _
  by_cases good:|s|≤W
  · have su:s*u≤W*|u|:=absprod.trans (mul_le_mul_of_nonneg_right good (abs_nonneg _))
    have us:-s*u≤W*|u|:=by
      have h:(-s)*u≤|(-s)| * |u|:=by rw [←abs_mul];exact le_abs_self _
      rw [abs_neg] at h;exact h.trans (mul_le_mul_of_nonneg_right good (abs_nonneg _))
    have hi:ratio n m u≤exp (W*|u|):=by
      simpa only [Real.exp_log ru] using Real.exp_le_exp.mpr (logu.2.trans su)
    have lo:1≤exp (W*|u|+20*(n:ℝ)*u^2)*ratio n m u:=by
      apply compare_log zero_lt_one ru
      rw [Real.log_one]
      linarith only [logu.1,us]
    exact ⟨hi.trans (le_add_of_nonneg_right E0),lo.trans (le_add_of_nonneg_right E0)⟩
  · have big:W≤|s|:=(lt_of_not_ge good).le
    have lift:∃ v:ℝ,(v=t ∨ v= -t) ∧ s*v=|s| * t:=by
      rcases le_or_gt 0 s with q|q
      · exact ⟨t,Or.inl rfl,by rw [abs_of_nonneg q]⟩
      · exact ⟨-t,Or.inr rfl,by rw [abs_of_neg q];ring⟩
    obtain ⟨v,hv,sv⟩:=lift
    have vv:|v|≤1/2:=hv.elim (fun h=>h ▸ th') (fun h=>h ▸ thn)
    have sq:v^2=t^2:=by rcases hv with rfl|rfl <;> ring
    have rv:=ratio_pos (n:=n) (m:=m) vv
    have lv: s*v-20*(n:ℝ)*t^2≤log (ratio n m v):=sq ▸ (log_ratio hm vv).1
    rw [sv] at lv
    have H:s*u+t*W/2≤|s| * t:=by
      have a:=mul_le_mul_of_nonneg_left ut (abs_nonneg s)
      have b:=mul_le_mul_of_nonneg_left big tp
      linarith only [a,b,absprod]
    have ϕ:0≤|s| * t-t*W/2:=by
      have hh:=mul_le_mul_of_nonneg_left big tp
      nlinarith only [hh,mul_nonneg W0 tp]
    have hi:ratio n m u≤E*ratio n m v:=by
      apply compare_log ru rv
      linarith only [logu.2,H,lv]
    have lo:1≤E*ratio n m v:=by
      apply compare_log zero_lt_one rv
      rw [Real.log_one];linarith only [ϕ,lv]
    have vcap:ratio n m v≤ratio n m t+ratio n m (-t):=by
      rcases hv with rfl|rfl
      · exact le_add_of_nonneg_right rn.le
      · exact le_add_of_nonneg_left rp.le
    have cap:=mul_le_mul_of_nonneg_left vcap Ep.le
    exact ⟨(hi.trans cap).trans (le_add_of_nonneg_left (Real.exp_pos _).le),
      (lo.trans cap).trans (le_add_of_nonneg_left (mul_pos (Real.exp_pos _) ru).le)⟩

#print axioms log_ratio
#print axioms envelope
end KiwiLean.R404.Triangular.AnimalTilt
```

### Dec23AnimalTransport · f8c9ad7028ea6b4beb7cfaa79b503bae00bf5d45f93cbac26438090cd52004ba

```lean
import KiwiLean.R404.Dec23AnimalLaw
import KiwiLean.R404.Dec23AnimalTilt
import KiwiLean.R398.ArmDomain
/-! Unconditional finite-n, two-sided comparison between actual size
probabilities near p=1/2. Almost all the mass comes from animal boundaries
with very nearly n vertices, up to a tunable additive exceptional mass.
The latter is controlled by the total probabilities at the two tilted
parameters, so no regularity or lower bound for critical cluster size is
an input to the comparison. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm AnimalTilt

def animalProbability (u:ℝ) (wu:|u|≤1) : Icc (0:ℝ) 1 :=
  ⟨(1+u)/2,by obtain ⟨lo,hi⟩:=abs_le.mp wu;constructor <;> linarith⟩

private def halfWeight (n m:ℕ):ℝ:=(1/2:ℝ)^n*(1/2:ℝ)^m

private theorem animal_weight_shift (n m:ℕ) (u:ℝ) (wu:|u|≤1) :
    ratio n m u*halfWeight n m =
    ((animalProbability u wu:ℝ)^n*(1-(animalProbability u wu:ℝ))^m) := by
  calc
    _ = ((1+u)*(1/2))^n*((1-u)*(1/2))^m := by rw [mul_pow,mul_pow];unfold ratio halfWeight;ring
    _ = _ := by change _=((1+u)/2)^n*(1-(1+u)/2)^m;congr 2 <;> ring

private theorem animal_sum_ratio {n:ℕ} (hn:0<n) (u:ℝ) (hu:|u|≤1):
    HasSum (fun a:Animal n=>ratio n (animalBoundary a.val).card u*halfWeight n (animalBoundary a.val).card)
      (fullVolumeMass (animalProbability u hu) n):=by
  simp_rw [animal_weight_shift _ _ u hu]
  exact hasSum_animal_size_law _ hn

private theorem animal_sum_half {n:ℕ} (hn:0<n) :
    HasSum (fun a:Animal n=>halfWeight n (animalBoundary a.val).card) (fullVolumeMass critical n):=by
  simpa only [halfWeight,critical,show 1-(1/2:ℝ)=1/2 by norm_num] using (hasSum_animal_size_law critical hn)

theorem true_cluster_atom_tilt {n:ℕ} (hn:0<n) {u t W:ℝ} (tp:0≤t) (th:t≤1/2) (ut:|u|≤t/2) (W0:0≤W):
    let wu:|u|≤1:=ut.trans (by linarith)
    let E:=exp (20*(n:ℝ)*t^2-t*W/2)
    fullVolumeMass (animalProbability u wu) n ≤ exp (W*|u|)*fullVolumeMass critical n + 2*E ∧
    fullVolumeMass critical n ≤ exp (W*|u|+20*(n:ℝ)*u^2)*fullVolumeMass (animalProbability u wu) n + 2*E := by
  intro wu E
  let h1:|t|≤1:=by rw [abs_of_nonneg tp];linarith
  let h2:|-t|≤1:=by rwa [abs_neg]
  let plus:=animalProbability t h1
  let minus:=animalProbability (-t) h2
  have P:=animal_sum_ratio hn t h1
  have N:=animal_sum_ratio hn (-t) h2
  have ref:=animal_sum_half hn
  have test:=animal_sum_ratio hn u wu
  have rest:=((P.add N).mul_left E)
  have cut:E*(fullVolumeMass plus n + fullVolumeMass minus n)≤2*E:=by
    have q:fullVolumeMass plus n≤1:=measureReal_le_one
    have r:fullVolumeMass minus n≤1:=measureReal_le_one
    have e:0<E:=Real.exp_pos _
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add q r) e.le]
  have err1:=add_le_add (le_refl (exp (W*|u|)*fullVolumeMass critical n)) cut
  have err2:=add_le_add (le_refl (exp (W*|u|+20*(n:ℝ)*u^2)*fullVolumeMass (animalProbability u wu) n)) cut
  have wm(a:Animal n):0≤halfWeight n (animalBoundary a.val).card:=by unfold halfWeight;positivity
  have raw(a:Animal n):=envelope (show (animalBoundary a.val).card≤9*n from (animalBoundary_card_le _).trans_eq (congrArg (9*·) a.property.1)) tp th ut W0
  constructor
  · apply le_trans _ err1
    apply hasSum_le _ test ((ref.mul_left _).add rest)
    intro a
    have e:=mul_le_mul_of_nonneg_right (raw a).1 (wm a)
    dsimp only [E,Function.comp_apply,Pi.add_apply,Pi.mul_apply] at *
    linarith only [e]
  · apply le_trans _ err2
    apply hasSum_le _ ref ((test.mul_left _).add rest)
    intro a
    have e:=mul_le_mul_of_nonneg_right (raw a).2 (wm a)
    dsimp only [E,Function.comp_apply,Pi.add_apply,Pi.mul_apply] at *
    linarith only [e]

#print axioms true_cluster_atom_tilt
end KiwiLean.R404.Triangular
```

### Dec23AnimalFlatness · 5bbc8ac58ef827ed2ed2bb57add6fb7a4015bc3dcb24f056c2307383e4258653

```lean
import KiwiLean.R404.Dec23AnimalTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Genuine finite-size stability in the central subwindow. It compares
the literal size law at two Bernoulli parameters, not a subsequential
limiting profile or an abstract coefficient sequence. The scale proved
here is o(1/sqrt(n log n)); Stauffer's critical transition occurs farther
out, at n^(-36/91). -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

def sizeObservationScale (n:ℕ):ℝ:=sqrt ((n:ℝ)*log (n:ℝ))

theorem central_size_comparison (H:ℝ) (H0:0≤H) :
    ∀ᶠ n:ℕ in atTop, ∀p:Icc (0:ℝ) 1,
      sizeObservationScale n*|2*(p:ℝ)-1|≤1 →
      |fullVolumeMass p n-fullVolumeMass critical n| ≤
      (exp ((80*(H+1)+20)*(sizeObservationScale n*|2*(p:ℝ)-1|))-1)*fullVolumeMass critical n +
      2*(n:ℝ)^(-(H+1)) := by
  let A:=H+1
  have Ap:0<A:=by dsimp only [A];linarith
  have A1:1≤A:=by dsimp only [A];linarith
  have base:Tendsto (fun n:ℕ=>log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    change Tendsto ((fun x:ℝ=>log x/x) ∘ (Nat.cast:ℕ→ℝ)) atTop (𝓝 0)
    exact isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have cut:Tendsto (fun n:ℕ=>A*sqrt (log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero,mul_zero] using (base.sqrt.const_mul A)
  have largeLog:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),largeLog.eventually_ge_atTop 2,cut.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with n hn log2 cutoff p small
  let x:ℝ:=n
  let b:=sqrt (log x/x)
  let t:=A*b
  let s:=sizeObservationScale n
  let u:=2*(p:ℝ)-1
  let W:=80*x*t
  have xp:0<x:=Nat.cast_pos.mpr hn
  have lp:0<log x:=by change 2≤log x at log2;linarith
  have bp:0<b:=Real.sqrt_pos.mpr (div_pos lp xp)
  have tp:0<t:=mul_pos Ap bp
  have b2:b^2=log x/x:=Real.sq_sqrt (div_pos lp xp).le
  have b2x:x*b^2=log x:=by rw [b2];field_simp
  have sx:s=x*b:=by
    change sqrt (x*log x)=x*b
    rw [←Real.sqrt_sq (mul_pos xp bp).le]
    congr 1
    rw [mul_pow,b2]
    field_simp
  have sp:0<s:=by rw [sx];exact mul_pos xp bp
  have sb:s*b=log x:=by rw [sx];nlinarith only [b2x]
  have us:s*|u|≤1:=small
  have ub:|u|≤b:=le_of_mul_le_mul_left (us.trans (by rw [sb];linarith only [log2])) sp
  have room:|u|≤t/2:=by
    apply le_of_mul_le_mul_left _ sp
    apply us.trans
    have eq:s*(t/2)=A*log x/2:=by dsimp only [t];rw [←sb];ring
    rw [eq];linarith only [mul_le_mul_of_nonneg_right A1 lp.le,log2]
  have W0:0≤W:=by dsimp only [W];positivity
  have h:=true_cluster_atom_tilt hn tp.le (show t≤1/2 from cutoff.le) room W0
  have pv:animalProbability u (room.trans (by linarith only [cutoff]))=p:=by
    apply Subtype.ext;change (1+(2*(p:ℝ)-1))/2=p;ring
  dsimp only at h
  rw [pv] at h
  have t2:x*t^2=A^2*log x:=by dsimp only [t];rw [mul_pow,←b2x];ring
  have ex:exp (20*x*t^2-t*W/2)≤x^(-A):=by
    rw [Real.rpow_def_of_pos xp]
    apply Real.exp_le_exp.mpr
    have qA:A≤20*A^2:=by nlinarith only [A1,sq_nonneg (A-1)]
    calc
      _ = -20*(x*t^2):=by dsimp only [W];ring
      _ = -20*(A^2*log x):=by rw [t2]
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_right qA lp.le]
  let J:=(80*A+20)*(s*|u|)
  have j0:0≤J:=by dsimp only [J];positivity
  have Wu:W*|u|=80*A*(s*|u|):=by dsimp only [W,t];rw [sx];ring
  have basic:W*|u|≤J:=by dsimp only [J];rw [Wu];nlinarith only [mul_nonneg sp.le (abs_nonneg u)]
  have accurate:W*|u|+20*x*u^2≤J:=by
    have st:=mul_le_mul_of_nonneg_right ub (abs_nonneg u)
    rw [←pow_two,sq_abs] at st
    have sc:=mul_le_mul_of_nonneg_left st xp.le
    dsimp only [J]
    rw [Wu,sx]
    nlinarith only [sc]
  have qr:0≤fullVolumeMass critical n:=measureReal_nonneg
  have qu:0≤fullVolumeMass p n:=measureReal_nonneg
  have right:=h.1.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr basic) qr) (mul_le_mul_of_nonneg_left ex (by norm_num)))
  have left:=h.2.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr accurate) qu) (mul_le_mul_of_nonneg_left ex (by norm_num)))
  change |fullVolumeMass p n-fullVolumeMass critical n|≤(exp J-1)*fullVolumeMass critical n+2*x^(-A)
  rcases le_total (fullVolumeMass critical n) (fullVolumeMass p n) with pos|neg
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)]
    linarith only [right]
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)]
    have step:=mul_le_mul_of_nonneg_left neg (sub_nonneg.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr j0))
    linarith only [left,step]

/-- Unconditional flatness of the literal exact-size distribution in the
central subwindow, after a polynomially small additive floor of arbitrary
order. In particular this gives the true relative error along every
subsequence carrying a polynomial amount of exact-size mass. -/
theorem critical_size_flatness {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0)) {H:ℝ} (H0:0≤H) :
    Tendsto (fun n=>|fullVolumeMass (p n) n-fullVolumeMass critical n|/
      (fullVolumeMass critical n+(n:ℝ)^(-H))) atTop (𝓝 0) := by
  let C:=80*(H+1)+20
  let a(n:ℕ):=sizeObservationScale n*|2*(p n:ℝ)-1|
  have C0:0≤C:=by dsimp only [C];linarith
  have inv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have power:Tendsto (fun n:ℕ=>exp (C*a n)-1) atTop (𝓝 0):=by
    have pow0:Tendsto (fun n=>C*a n) atTop (𝓝 (0:ℝ)):=by simpa only [a,mul_zero] using scale.const_mul C
    have e:Tendsto (fun n=>Real.exp (C*a n)) atTop (𝓝 1):=by
      rw [←Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp pow0
    simpa only [sub_self] using e.sub_const 1
  have goalLim:Tendsto (fun n:ℕ=>(exp (C*a n)-1)+2/(n:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using power.add (inv.const_mul 2)
  apply squeeze_zero' _ _ goalLim
  · exact Filter.Eventually.of_forall fun n=>div_nonneg (abs_nonneg _) (add_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  filter_upwards [central_size_comparison H H0,scale.eventually (eventually_lt_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)]
    with n Hn small hn
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have hqr:0≤fullVolumeMass critical n:=measureReal_nonneg
  have po:0<(n:ℝ)^(-H):=Real.rpow_pos_of_pos np _
  have den:0<fullVolumeMass critical n+(n:ℝ)^(-H):=add_pos_of_nonneg_of_pos hqr po
  have a0:0≤a n:=mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have ex0:0≤exp (C*a n)-1:=sub_nonneg.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg C0 a0))
  apply (div_le_iff₀ den).mpr
  refine (Hn (p n) small.le).trans ?_
  have split:(n:ℝ)^(-(H+1))=(n:ℝ)^(-H)/(n:ℝ):=by
    rw [show -(H+1)= -H-1 by ring,Real.rpow_sub np,Real.rpow_one]
  rw [split]
  change (exp (C*a n)-1)*fullVolumeMass critical n+2*((n:ℝ)^(-H)/(n:ℝ)) ≤ _
  calc
    _ = (exp (C*a n)-1)*fullVolumeMass critical n+(2/(n:ℝ))*((n:ℝ)^(-H)):=by ring
    _ ≤ (exp (C*a n)-1)*(fullVolumeMass critical n+(n:ℝ)^(-H))+
          (2/(n:ℝ))*(fullVolumeMass critical n+(n:ℝ)^(-H)):=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right po.le) ex0)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hqr) (by positivity))
    _ = _:=by ring

#print axioms central_size_comparison
#print axioms critical_size_flatness
end KiwiLean.R404.Triangular
```

