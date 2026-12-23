import KiwiLean.R404.TriangularDyadicDecomposition
import KiwiLean.R404.TriangularReservoirScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Native replay of the four original, previously strictly checked files. No theorem names or proof bodies changed. The previous receipts provide exact original source, compiler version, and axiom audits. -/
section Replay_Dec23AnimalLaw
/-! Exact animal decomposition of the literal full-plane size law. The
boundary cost counts only exterior neighbors, not edges with multiplicity.
No finite box or independent new probability model is substituted. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators
namespace KiwiLean.R404.Triangular

def animalNeighbors (x:Site):Finset Site:=
  ((finite_boxAround x 1).toFinset).filter (adjacent x)

theorem mem_animalNeighbors {x y:Site}:y∈animalNeighbors x ↔ adjacent x y:=by
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨(finite_boxAround x 1).mem_toFinset.mpr (adjacent_latticeDist_le_one h),h⟩

def animalBoundary (S:Finset Site):Finset Site:=(S.biUnion animalNeighbors)\S

theorem mem_animalBoundary {S:Finset Site} {z:Site}:z∈animalBoundary S ↔
    (∃x∈S,adjacent x z) ∧ z∉S:=by simp [animalBoundary,mem_animalNeighbors]

theorem animalBoundary_card_le (S:Finset Site):(animalBoundary S).card≤9*S.card:=by
  have one(x:Site):(animalNeighbors x).card≤9:=by
    have H:=((finite_boxAround x 1).toFinset).card_filter_le (adjacent x)
    refine H.trans_eq ?_
    rw [← Set.ncard_eq_toFinset_card _ (finite_boxAround x 1),ncard_boxAround]
    norm_num
  calc
    _ ≤ (S.biUnion animalNeighbors).card:=Finset.card_le_card Finset.sdiff_subset
    _ ≤ ∑x∈S,(animalNeighbors x).card:=Finset.card_biUnion_le
    _ ≤ ∑_x∈S,9:=Finset.sum_le_sum (fun x _=>one x)
    _ = _:=by simp [Nat.mul_comm]

def Animal (n:ℕ):= {S:Finset Site // S.card=n ∧ (0:Site)∈S ∧ ∀ x∈S,Walk (S:Set Site) 0 x}

instance (n:ℕ):Countable (Animal n):=Subtype.val_injective.countable

def animalAtom {n:ℕ} (a:Animal n):Set Config:={ω|originCluster ω=(a.val:Set Site)}

theorem animalAtom_eq_cylinder {n:ℕ} (a:Animal n) : animalAtom a=
    ((a.val∪animalBoundary a.val:Finset Site):Set Site).pi
      (fun x=>({decide (x∈a.val)}:Set Bool)):=by
  let S:=a.val
  ext ω
  constructor
  · intro h z hz
    change originCluster ω=(S:Set Site) at h
    change ω z=decide (z∈S)
    by_cases inside:z∈S
    · have hC:z∈originCluster ω:=by rw [h];exact inside
      simpa only [decide_eq_true inside] using (show ω z=true from (mem_originCluster_iff_walk.mp hC).target_mem)
    · have zb:z∈animalBoundary S:=(Finset.mem_union.mp hz).resolve_left inside
      obtain ⟨⟨y,ys,yz⟩,_⟩:=mem_animalBoundary.mp zb
      have hy:y∈originCluster ω:=by rw [h];exact ys
      have zc:ω z=false:=by
        cases col:ω z with
        | false=>rfl
        | true=>
          have zw:=mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp hy).tail yz col)
          have got:z∈(S:Set Site):=h ▸ zw
          exact (inside got).elim
      simpa only [decide_eq_false inside] using zc
  · intro h
    have enters(x:Site)(hx:x∈S):ω x=true:=by
      have hh:ω x=decide (x∈S):=h x (show x∈a.val∪animalBoundary a.val from Finset.mem_union_left _ hx)
      simpa only [decide_eq_true hx] using hh
    have noexit(x:Site)(hx:x∈animalBoundary S):ω x=false:=by
      have hh:ω x=decide (x∈S):=h x (show x∈a.val∪animalBoundary a.val from Finset.mem_union_right _ hx)
      simpa only [decide_eq_false (mem_animalBoundary.mp hx).2] using hh
    apply Set.Subset.antisymm
    · intro z hz
      rcases (mem_originCluster_iff_walk.mp hz).stay_or_first_exit (show (0:Site)∈(S:Set Site) from a.property.2.1) with stay|⟨x,y,w,xy,yOpen,yOut⟩
      · exact stay.target_mem.2
      · have block:=noexit y (mem_animalBoundary.mpr ⟨⟨x,w.target_mem.2,xy⟩,yOut⟩)
        have red:ω y=true:=yOpen
        simp [block] at red
    · intro z hz
      exact mem_originCluster_iff_walk.mpr ((a.property.2.2 z hz).mono (fun x hx=>enters x hx))

theorem measurableSet_animalAtom {n:ℕ} (a:Animal n):MeasurableSet (animalAtom a):=by
  rw [animalAtom_eq_cylinder]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _=>measurableSet_singleton _)

theorem animalAtom_probability (p:Icc (0:ℝ) 1) {n:ℕ} (a:Animal n):
    (siteLaw p).real (animalAtom a)=(p:ℝ)^n*(1-(p:ℝ))^(animalBoundary a.val).card:=by
  rw [animalAtom_eq_cylinder,measureReal_def,siteLaw,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _),ENNReal.toReal_prod]
  have yes:(bernoulliMeasure true false p {true}).toReal=(p:ℝ):=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (mem_singleton true) (by simp)
  have no:(bernoulliMeasure true false p {false}).toReal=1-(p:ℝ):=by
    change (bernoulliMeasure true false p).real {false}=1-(p:ℝ)
    rw [bernoulliMeasure_real_apply p (measurableSet_singleton false)]
    simp [unitInterval.symm]
  have dis:Disjoint a.val (animalBoundary a.val):=Finset.disjoint_left.mpr fun _ h h'=>(mem_animalBoundary.mp h').2 h
  rw [Finset.prod_union dis]
  congr 1
  · calc
      _ = ∏_x∈a.val,(p:ℝ):=by
        apply Finset.prod_congr rfl;intro x hx
        simp only [decide_eq_true hx,yes]
      _ = _:=by simp [a.property.1]
  · rw [←Finset.prod_const]
    apply Finset.prod_congr rfl;intro x hx
    simp only [decide_eq_false (mem_animalBoundary.mp hx).2,no]

theorem animalAtom_partition {n:ℕ} (hn:0<n):
    (⋃a:Animal n,animalAtom a)={ω:Config|clusterVolume ω=(n:ℕ∞)}:=by
  ext ω
  constructor
  · intro h
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp h
    change (originCluster ω).encard=n
    rw [show originCluster ω=(a.val:Set Site) from ha,Set.encard_coe_eq_coe_finsetCard,a.property.1]
  · intro h
    change (originCluster ω).encard=(n:ℕ∞) at h
    have fin:Set.Finite (originCluster ω):=Set.finite_of_encard_eq_coe h
    let S:=fin.toFinset
    have CS:(S:Set Site)=originCluster ω:=fin.coe_toFinset
    have count:S.card=n:=by exact_mod_cast ((Set.encard_coe_eq_coe_finsetCard S).symm.trans ((congrArg Set.encard CS).trans h))
    have rooted:0∈S:=by
      obtain ⟨x,hx⟩:=Finset.card_pos.mp (count ▸ hn)
      have reachable:=mem_originCluster_iff_walk.mp (CS ▸ (show x∈(S:Set Site) from hx))
      exact fin.mem_toFinset.mpr ((origin_mem_iff ω).mpr reachable.1)
    have paths:∀ x∈S,Walk (S:Set Site) 0 x:=by
      intro x hx
      rw [CS]
      have hw:=mem_originCluster_iff_walk.mp (fin.mem_toFinset.mp hx)
      exact (hw.restrict_of_component (fun _ u=>mem_originCluster_iff_walk.mpr u)).mono inter_subset_right
    exact Set.mem_iUnion.mpr ⟨⟨S,count,rooted,paths⟩,CS.symm⟩

/-- All indices are literal finite animals. Exact animal formula, for all
positive sizes and both endpoints p=0,1. -/
theorem hasSum_animal_size_law (p:Icc (0:ℝ) 1) {n:ℕ} (hn:0<n):
    HasSum (fun a:Animal n=>(p:ℝ)^n*(1-(p:ℝ))^(animalBoundary a.val).card) (fullVolumeMass p n):=by
  let μ:=siteLaw p
  have D:Pairwise (Disjoint on (animalAtom (n:=n))):=by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro ω ha hb
    apply ne
    apply Subtype.ext
    apply Finset.coe_injective
    exact (show originCluster ω=(a.val:Set Site) from ha).symm.trans hb
  have e:μ (⋃a:Animal n,animalAtom a)=∑'a:Animal n,μ (animalAtom a):=measure_iUnion D measurableSet_animalAtom
  have ht:(∑'a:Animal n,μ (animalAtom a))≠⊤:=e ▸ measure_ne_top μ _
  have hs:HasSum (fun a:Animal n=>(μ (animalAtom a)).toReal) ((∑'a:Animal n,μ (animalAtom a)).toReal):=by
    rw [ENNReal.tsum_toReal_eq (fun a=>measure_ne_top μ (animalAtom a))]
    exact ENNReal.hasSum_toReal ht
  rw [←e,animalAtom_partition hn] at hs
  exact hs.congr_fun (fun a=>(animalAtom_probability p a).symm)

#print axioms animalAtom_eq_cylinder
#print axioms animalBoundary_card_le
#print axioms hasSum_animal_size_law
end KiwiLean.R404.Triangular
end
end Replay_Dec23AnimalLaw

section Replay_Dec23AnimalTilt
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
end
end Replay_Dec23AnimalTilt

section Replay_Dec23AnimalTransport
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
end
end Replay_Dec23AnimalTransport

section Replay_Dec23AnimalFlatness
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
end
end Replay_Dec23AnimalFlatness
