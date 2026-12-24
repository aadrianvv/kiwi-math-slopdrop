import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import KiwiLean.R404.Dec23AnimalCentral
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularClippedMoments
import KiwiLean.R404.TriangularMicroscopicArm
/-! Adaptive finite-cluster transcripts. A record with o occupied and c
vacant revealed sites has likelihood (1+u)^o (1-u)^c relative to the
fair law. Normalization at every bias forces E[o]=E[c] at criticality.
Hellinger coarsening then costs only that expected revealed volume,
not the area of the full board or a logarithm of the event probability. -/
noncomputable section
namespace KiwiLean.R404.ExposureEntropy
open Real Set Filter
open scoped BigOperators Topology

def tilt (o c:ℕ)(u:ℝ):ℝ:=(1+u)^o*(1-u)^c

theorem fair_score {α:Type*}[Fintype α](a:α→ℝ)(o c:α→ℕ)
    (norm:∀u:ℝ,|u|<1→∑i,a i*tilt (o i) (c i) u=1):
    ∑i,a i*(o i:ℝ)=∑i,a i*(c i:ℝ):=by
  have H(i:α):HasDerivAt (fun u:ℝ=>a i*tilt (o i) (c i) u) (a i*((o i:ℝ)-(c i:ℝ))) 0:=by
    let x:=((hasDerivAt_id (0:ℝ)).const_add 1).pow (o i)
    let y:=((hasDerivAt_id (0:ℝ)).const_sub 1).pow (c i)
    simpa [tilt,sub_eq_add_neg] using (x.mul y).const_mul (a i)
  have D:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset α)) (A:=fun i u=>a i*tilt (o i) (c i) u)
    (A':=fun i=>a i*((o i:ℝ)-(c i:ℝ))) (x:=0) (fun i _=>H i)
  have near:(fun u:ℝ=>∑i,a i*tilt (o i) (c i) u)=ᶠ[𝓝 0] (fun _=>1):=by
    filter_upwards [Ioo_mem_nhds (a:=(-1:ℝ)) (b:=1) (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with u hr
    exact norm u (abs_lt.mpr hr)
  have zero:∑i,a i*((o i:ℝ)-(c i:ℝ))=0:=(D.congr_of_eventuallyEq near.symm).unique (hasDerivAt_const (0:ℝ) 1)
  simp_rw [mul_sub] at zero
  rw [Finset.sum_sub_distrib] at zero
  exact sub_eq_zero.mp zero

private theorem projected {α:Type*}(S:Finset α)(p q:α→ℝ)(p0:∀i,0≤p i)(q0:∀i,0≤q i):
    (Real.sqrt (∑i∈S,p i)-Real.sqrt (∑i∈S,q i))^2≤∑i∈S,(Real.sqrt (p i)-Real.sqrt (q i))^2:=by
  have CS:=Real.sum_sqrt_mul_sqrt_le S p0 q0
  have se:∑i∈S,(Real.sqrt (p i)-Real.sqrt (q i))^2=(∑i∈S,p i)+(∑i∈S,q i)-2*(∑i∈S,Real.sqrt (p i)*Real.sqrt (q i)):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    nlinarith only [Real.sq_sqrt (p0 i),Real.sq_sqrt (q0 i)]
  rw [se]
  nlinarith only [CS,Real.sq_sqrt (Finset.sum_nonneg (s:=S) (fun i _=>p0 i)),Real.sq_sqrt (Finset.sum_nonneg (s:=S) (fun i _=>q0 i))]

private theorem affinity_atom (o c:ℕ){u:ℝ}(p:0<1+u)(q:0<1-u):
    1+((o:ℝ)*Real.log (1+u)+(c:ℝ)*Real.log (1-u))/2 ≤ Real.sqrt (tilt o c u):=by
  have pos:0<tilt o c u:=mul_pos (pow_pos p _) (pow_pos q _)
  have logt:Real.log (tilt o c u)=(o:ℝ)*Real.log (1+u)+(c:ℝ)*Real.log (1-u):=by
    rw [tilt,Real.log_mul (pow_pos p _).ne' (pow_pos q _).ne',Real.log_pow,Real.log_pow]
  have z:=Real.add_one_le_exp (Real.log (tilt o c u)/2)
  rw [Real.exp_half,Real.exp_log pos,logt] at z
  linarith only [z]

theorem record_hellinger {α:Type*}[Fintype α](a:α→ℝ)(a0:∀i,0≤a i)(o c:α→ℕ)
    (norm:∀u:ℝ,|u|<1→∑i,a i*tilt (o i) (c i) u=1)
    (S:Finset α){u:ℝ}(small:|u|≤1/2):
    (Real.sqrt (∑i∈S,a i*tilt (o i) (c i) u)-Real.sqrt (∑i∈S,a i))^2 ≤
      2*u^2*(∑i,a i*(o i:ℝ)):=by
  have up:=abs_le.mp small
  have p:0<1+u:=by linarith only [up.1]
  have q:0<1-u:=by linarith only [up.2]
  let b(i:α):=a i*tilt (o i) (c i) u
  have g(i:α):0≤tilt (o i) (c i) u:=mul_nonneg (pow_nonneg p.le _) (pow_nonneg q.le _)
  have b0(i:α):0≤b i:=mul_nonneg (a0 i) (g i)
  have pia:∑i,a i=1:=by simpa [tilt] using norm 0 (by norm_num)
  have pib:∑i,b i=1:=norm u (small.trans_lt (by norm_num))
  let m:=∑i,a i*(o i:ℝ)
  have m0:0≤m:=Finset.sum_nonneg (fun i _=>mul_nonneg (a0 i) (Nat.cast_nonneg _))
  have bal:(∑i,a i*(c i:ℝ))=m:=(fair_score a o c norm).symm
  have atom (i:α): (Real.sqrt (b i)-Real.sqrt (a i))^2 ≤ b i-a i-
      (a i*(o i:ℝ)*Real.log (1+u)+a i*(c i:ℝ)*Real.log (1-u)):=by
    have mul:=mul_le_mul_of_nonneg_left (affinity_atom (o i) (c i) p q) (a0 i)
    have root:Real.sqrt (a i)*Real.sqrt (b i)=a i*Real.sqrt (tilt (o i) (c i) u):=by
      rw [show b i=a i*tilt (o i) (c i) u from rfl,Real.sqrt_mul (a0 i),←mul_assoc,Real.mul_self_sqrt (a0 i)]
    nlinarith only [mul,root,Real.sq_sqrt (b0 i),Real.sq_sqrt (a0 i)]
  have sum:∑i,(Real.sqrt (b i)-Real.sqrt (a i))^2 ≤ -m*Real.log (1-u^2):=by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>atom i)).trans_eq
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,
        pib,pia,bal,show (∑i,a i*(o i:ℝ))=m from rfl,show 1-u^2=(1+u)*(1-u) by ring,Real.log_mul p.ne' q.ne']
    ring
  have u2:u^2≤1/4:=by nlinarith only [sq_abs u,(sq_le_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ)≤1/2)).mpr small]
  have denom:0<1-u^2:=by linarith only [u2]
  have rat:(1-u^2)⁻¹-1 ≤ 2*u^2:=by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ denom]
    nlinarith only [sq_nonneg u,mul_nonneg (sq_nonneg u) (show 0≤1-2*u^2 by linarith only [u2])]
  have logbound:-Real.log (1-u^2)≤2*u^2:=by linarith only [Real.one_sub_inv_le_log_of_pos denom,rat]
  apply (projected S b a b0 a0).trans
  apply (Finset.sum_le_univ_sum_of_nonneg (fun i=>sq_nonneg (Real.sqrt (b i)-Real.sqrt (a i)))).trans
  apply sum.trans
  simpa only [neg_mul,mul_neg,mul_comm m] using mul_le_mul_of_nonneg_right logbound m0

#print axioms fair_score
#print axioms record_hellinger
end KiwiLean.R404.ExposureEntropy

/-! Exact stopped exploration on an arbitrary finite piece of the triangular
lattice, from any set of start sites. A leaf consists of every reached
occupied site, the tested vacant starts, and the vacant neighboring
sites inside the board. Untested colors are genuinely integrated out. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators

def reached (B A:Finset Site)(ω:Config):Finset Site:=
  B.filter (fun y=>∃x∈A,Walk (openSites ω ∩ (B:Set Site)) x y)

theorem mem_reached {B A:Finset Site}{ω:Config}{y:Site}:y∈reached B A ω ↔
    ∃x∈A,Walk (openSites ω ∩ (B:Set Site)) x y:=by
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · rintro ⟨x,hx,w⟩
    exact Finset.mem_filter.mpr ⟨w.target_mem.2,x,hx,w⟩

theorem reached_sub_board (B A:Finset Site)(ω:Config):reached B A ω⊆B:=Finset.filter_subset _ _

def vacancy (B A C:Finset Site):Finset Site:=((A∩B)\C) ∪ ((animalBoundary C)∩B)

theorem vacancy_out {B A C:Finset Site}{y:Site}(h:y∈vacancy B A C):y∉C:=by
  rcases Finset.mem_union.mp h with left|right
  · exact (Finset.mem_sdiff.mp left).2
  · exact (mem_animalBoundary.mp (Finset.mem_inter.mp right).1).2

theorem vacant_bits {B A:Finset Site}{ω:Config}{y:Site}
    (h:y∈vacancy B A (reached B A ω)):ω y=false:=by
  have out:=vacancy_out h
  cases b:ω y with
  | false=>rfl
  | true=>
    exfalso;apply out;apply mem_reached.mpr
    rcases Finset.mem_union.mp h with fromStart|fromEdge
    · obtain ⟨inA,inB⟩:=Finset.mem_inter.mp (Finset.mem_sdiff.mp fromStart).1
      exact ⟨y,inA,Walk.refl ⟨b,inB⟩⟩
    · obtain ⟨bd,inB⟩:=Finset.mem_inter.mp fromEdge
      obtain ⟨⟨x,hx,xy⟩,_⟩:=mem_animalBoundary.mp bd
      obtain ⟨r,ra,path⟩:=mem_reached.mp hx
      exact ⟨r,ra,path.tail xy ⟨b,inB⟩⟩

def Leaf (B A:Finset Site):= ↥(Set.range (reached B A))
instance (B A:Finset Site):Finite (Leaf B A):=by
  apply Finite.of_injective (fun a:Leaf B A => (⟨a.val,Finset.mem_powerset.mpr (by
    obtain ⟨ω,h⟩:=a.property;rw [←h];exact reached_sub_board B A ω)⟩:↥B.powerset))
  intro a b h;exact Subtype.ext (congrArg (fun x:↥B.powerset=>x.val) h)
noncomputable instance (B A:Finset Site):Fintype (Leaf B A):=Fintype.ofFinite _

def atom {B A:Finset Site}(a:Leaf B A):Set Config:={ω|reached B A ω=a.val}

def cylinder (C D:Finset Site):Set Config:=
  ((C∪D:Finset Site):Set Site).pi (fun x=>({decide (x∈C)}:Set Bool))

theorem atom_eq_cylinder {B A:Finset Site}(a:Leaf B A):
    atom a=cylinder a.val (vacancy B A a.val):=by
  obtain ⟨ω₀,orig⟩:=a.property
  let C:=a.val
  have C₀:reached B A ω₀=C:=orig
  ext ω
  constructor
  · intro h x test
    change reached B A ω=C at h
    change ω x=decide (x∈C)
    by_cases yes:x∈C
    · have r:x∈reached B A ω:=h ▸ yes
      obtain ⟨y,_,w⟩:=mem_reached.mp r
      simpa only [decide_eq_true yes] using (show ω x=true from w.target_mem.1)
    · have q:x∈vacancy B A C:=(Finset.mem_union.mp test).resolve_left yes
      rw [←h] at q
      simpa only [decide_eq_false yes] using vacant_bits q
  · intro bits
    have occ (x:Site)(hx:x∈C):ω x=true:=by
      have hh:ω x=decide (x∈C):=bits x (Finset.mem_union_left (vacancy B A C) hx)
      simpa only [decide_eq_true hx] using hh
    have vac (x:Site)(hx:x∈vacancy B A C):ω x=false:=by
      have hh:ω x=decide (x∈C):=bits x (Finset.mem_union_right C hx)
      simpa only [decide_eq_false (vacancy_out hx)] using hh
    change reached B A ω=C
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨r,ra,w⟩:=mem_reached.mp hz
      have rC:r∈C:=by
        by_contra outside
        have shut:=vac r (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ra,w.1.2⟩,outside⟩))
        have red:ω r=true:=w.1.1
        simp [shut] at red
      rcases w.stay_or_first_exit (show r∈(C:Set Site) from rC) with stay|⟨x,y,v,xy,yOpen,yOut⟩
      · exact stay.target_mem.2
      · have shut:=vac y (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_animalBoundary.mpr ⟨⟨x,v.target_mem.2,xy⟩,yOut⟩,yOpen.2⟩))
        have red:ω y=true:=yOpen.1
        simp [shut] at red
    · intro z hz
      obtain ⟨r,ra,w⟩:=mem_reached.mp (show z∈reached B A ω₀ from C₀ ▸ hz)
      have good:=w.restrict_of_component (V:=(C:Set Site)) (fun _ v => C₀ ▸ mem_reached.mpr ⟨r,ra,v⟩)
      exact mem_reached.mpr ⟨r,ra,good.mono (V:=openSites ω∩(B:Set Site)) (fun x hx=>⟨occ x hx.2,hx.1.2⟩)⟩

theorem measurable_atom {B A:Finset Site}(a:Leaf B A):MeasurableSet (atom a):=by
  rw [atom_eq_cylinder];exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _=>measurableSet_singleton _)

theorem cylinder_probability {C D:Finset Site}(d:Disjoint C D)(p:Icc (0:ℝ) 1):
    (siteLaw p).real (cylinder C D)=(p:ℝ)^C.card*(1-(p:ℝ))^D.card:=by
  rw [cylinder,measureReal_def,siteLaw,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _),ENNReal.toReal_prod]
  have yes:(bernoulliMeasure true false p {true}).toReal=(p:ℝ):=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (mem_singleton true) (by simp)
  have no:(bernoulliMeasure true false p {false}).toReal=1-(p:ℝ):=by
    change (bernoulliMeasure true false p).real {false}=1-(p:ℝ)
    rw [bernoulliMeasure_real_apply p (measurableSet_singleton false)];simp [unitInterval.symm]
  rw [Finset.prod_union d]
  congr 1
  · rw [←Finset.prod_const];apply Finset.prod_congr rfl;intro x hx
    simp only [decide_eq_true hx,yes]
  · rw [←Finset.prod_const];apply Finset.prod_congr rfl;intro x hx
    simp only [decide_eq_false (fun h=>Finset.disjoint_left.mp d h hx),no]

theorem atom_probability {B A:Finset Site}(a:Leaf B A)(p:Icc (0:ℝ) 1):
    (siteLaw p).real (atom a)=(p:ℝ)^a.val.card*(1-(p:ℝ))^(vacancy B A a.val).card:=by
  rw [atom_eq_cylinder];exact cylinder_probability (Finset.disjoint_left.mpr (fun _ hc hd=>vacancy_out hd hc)) p

#print axioms atom_eq_cylinder
#print axioms atom_probability
end KiwiLean.R404.Triangular.BoardExposure



/-! Any observable of the stopped cluster record is controlled by the
*critical expected number of occupied sites actually found*. The number of
available lattice sites and the probability of the event are not charged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set MeasureTheory ProbabilityTheory Function Filter KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def reading (B A:Finset Site)(ω:Config):Leaf B A:=⟨reached B A ω,ω,rfl⟩

theorem fiber_measurable {B A:Finset Site}(a:Leaf B A):
    MeasurableSet ((reading B A) ⁻¹' ({a}:Set (Leaf B A))):=by
  have eq:(reading B A) ⁻¹' ({a}:Set (Leaf B A))=atom a:=by
    ext ω;change (reading B A ω=a)↔reached B A ω=a.val
    exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  rw [eq];exact measurable_atom a

private theorem reading_fiber {B A:Finset Site}(a:Leaf B A):
    (reading B A) ⁻¹' ({a}:Set (Leaf B A))=atom a:=by
  ext ω;change (reading B A ω=a)↔reached B A ω=a.val
  exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

theorem mass_sum {B A:Finset Site}(S:Finset (Leaf B A))(p:Icc (0:ℝ) 1):
    ∑a∈S,(siteLaw p).real (atom a)=(siteLaw p).real ((reading B A) ⁻¹' (S:Set (Leaf B A))):=by
  simpa only [reading_fiber] using sum_measureReal_preimage_singleton (μ:=siteLaw p) S
    (f:=reading B A) (fun a _=>fiber_measurable a) (fun _ _=>measure_ne_top _ _)

def fair {B A:Finset Site}(a:Leaf B A):ℝ:=(siteLaw critical).real (atom a)

theorem tilted {B A:Finset Site}(a:Leaf B A)(p:Icc (0:ℝ) 1):
    fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card (2*(p:ℝ)-1)=(siteLaw p).real (atom a):=by
  rw [fair,atom_probability,atom_probability,ExposureEntropy.tilt]
  change ((1/2:ℝ)^a.val.card*(1-1/2:ℝ)^(vacancy B A a.val).card)*_=_
  calc _ = ((1/2:ℝ)*(1+(2*(p:ℝ)-1)))^a.val.card *
          ((1-1/2:ℝ)*(1-(2*(p:ℝ)-1)))^(vacancy B A a.val).card:=by rw [mul_pow,mul_pow];ring
       _ = _:=by ring_nf

theorem score_normalization (B A:Finset Site)(u:ℝ)(h:|u|<1):
    ∑a:Leaf B A,fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card u=1:=by
  have q:=abs_lt.mp h
  let p:Icc (0:ℝ) 1:=⟨(1+u)/2,by constructor <;> linarith only [q.1,q.2]⟩
  have pu:2*(p:ℝ)-1=u:=by change 2*((1+u)/2)-1=u;ring
  have atom_eq(a:Leaf B A):fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card u=(siteLaw p).real (atom a):=by rw [←pu];exact tilted a p
  simp_rw [atom_eq]
  simpa only [Finset.coe_univ,Set.preimage_univ,probReal_univ] using mass_sum (Finset.univ:Finset (Leaf B A)) p

theorem hellinger {B A:Finset Site}(S:Finset (Leaf B A))(p:Icc (0:ℝ) 1)
    (small:|2*(p:ℝ)-1|≤1/2):
    let E:=(reading B A) ⁻¹' (S:Set (Leaf B A))
    (Real.sqrt ((siteLaw p).real E)-Real.sqrt ((siteLaw critical).real E))^2 ≤
      2*(2*(p:ℝ)-1)^2*(∑a:Leaf B A,fair a*(a.val.card:ℝ)):=by
  dsimp only
  have bound:=ExposureEntropy.record_hellinger (fun a:Leaf B A=>fair a) (fun _=>measureReal_nonneg)
    (fun a=>a.val.card) (fun a=>(vacancy B A a.val).card) (score_normalization B A) S small
  simp_rw [tilted] at bound
  rw [mass_sum] at bound
  simpa only [fair,mass_sum] using bound

theorem expected_explored {B A:Finset Site}:
    ∑a:Leaf B A,fair a*(a.val.card:ℝ)=∫ω, ((reached B A ω).card:ℝ) ∂siteLaw critical:=by
  let L:=Leaf B A
  let g(a:L):Config→ℝ:=(atom a).indicator (fun _=> (a.val.card:ℝ))
  have gI(a:L):Integrable (g a) (siteLaw critical):=(integrable_const _).indicator (measurable_atom a)
  have intg(a:L):∫ω,g a ω ∂siteLaw critical=fair a*(a.val.card:ℝ):=by
    rw [show g a=(atom a).indicator (fun _:Config=> (a.val.card:ℝ)) from rfl,integral_indicator (measurable_atom a),
        setIntegral_const,smul_eq_mul,fair]
  have sumg(ω:Config):∑a:L,g a ω=((reached B A ω).card:ℝ):=by
    rw [Finset.sum_eq_single (reading B A ω)]
    · rw [show g (reading B A ω)=(atom (reading B A ω)).indicator (fun _:Config=>((reached B A ω).card:ℝ)) from rfl,Set.indicator_of_mem (show ω∈atom (reading B A ω) from rfl)]
    · intro a _ ne
      apply Set.indicator_of_notMem
      intro got;apply ne;apply Subtype.ext;exact (show reached B A ω=a.val from got).symm
    · simp
  calc _=∑a:L,∫ω,g a ω ∂siteLaw critical:=Finset.sum_congr rfl (fun a _=>(intg a).symm)
       _=∫ω,∑a:L,g a ω ∂siteLaw critical:=(integral_finsetSum _ (fun a _=>gI a)).symm
       _=_:=integral_congr_ae (Filter.Eventually.of_forall sumg)

#print axioms score_normalization
#print axioms hellinger
#print axioms expected_explored
end KiwiLean.R404.Triangular.BoardExposure


/-! No near-critical input, four-arm estimate, Russo pivotal bound, or
scaling process appears. For every fair Euclidean one-arm amplitude, the
true moving Bernoulli laws have the same amplitude throughout the wider
small-tilt regime |2p-1| R^(91/96) → 0. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def diskBoard (R:ℝ):Finset Site:=(finite_euclideanDisk (R+1)).toFinset

theorem diskBoard_eq (R:ℝ):(diskBoard R:Set Site)={x|euclideanRadius x<R+1}:=(finite_euclideanDisk _).coe_toFinset

def hits (R:ℝ):Finset (Leaf (diskBoard R) {0}):=Finset.univ.filter (fun a=>∃x∈a.val,R≤euclideanRadius x)

theorem disk_arm_reading {R:ℝ}(rp:0<R):
    (reading (diskBoard R) {0}) ⁻¹' (hits R:Set (Leaf (diskBoard R) {0}))={ω|EuclideanArm R ω}:=by
  ext ω
  change reading (diskBoard R) {0} ω ∈ hits R ↔ EuclideanArm R ω
  rw [euclideanArm_iff_bounded_first_exit rp]
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,far⟩
    obtain ⟨r,rr,v⟩:=mem_reached.mp hx
    have rr0:r=0:=Finset.mem_singleton.mp rr
    subst r
    rw [diskBoard_eq] at v
    exact ⟨x,far,v.target_mem.2,v⟩
  · rintro ⟨x,far,_,v⟩
    refine ⟨x,mem_reached.mpr ⟨0,Finset.mem_singleton_self _,?_⟩,far⟩
    rwa [diskBoard_eq]

theorem reached_card_le_clipped {B:Finset Site}{R:ℝ}(sub:(B:Set Site)⊆latticeBox R)(ω:Config):
    ((reached B {0} ω).card:ℝ)≤truncatedVolume R ω:=by
  have inside:(reached B {0} ω:Set Site)⊆originCluster ω∩latticeBox R:=by
    intro x hx
    obtain ⟨r,rr,w⟩:=mem_reached.mp hx
    have eq:r=0:=Finset.mem_singleton.mp rr
    subst r
    exact ⟨mem_originCluster_iff_walk.mpr (w.mono inter_subset_left),sub w.target_mem.2⟩
  change ((reached B {0} ω).card:ℝ)≤((originCluster ω∩latticeBox R).ncard:ℝ)
  exact_mod_cast ((Set.ncard_coe_finset _).symm.le.trans (Set.ncard_le_ncard inside ((finite_latticeBox R).subset inter_subset_right)))

theorem disk_exposure_bound {R:ℝ}(leR:1≤R)(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1|≤1/2):
    (sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2≤
      2*(2*(p:ℝ)-1)^2*(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical):=by
  have rp:0<R:=zero_lt_one.trans_le leR
  have stopped:=hellinger (hits R) p small
  dsimp only at stopped
  rw [disk_arm_reading rp,expected_explored] at stopped
  apply stopped.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub:(diskBoard R:Set Site)⊆latticeBox (4*R):=by
    rw [diskBoard_eq];intro x hx
    change (siteRadius x:ℝ)≤4*R
    linarith only [latticeRadius_le_twice_euclidean x,(show euclideanRadius x<R+1 from hx),leR]
  exact integral_mono_of_nonneg (ae_of_all _ (fun ω=>Nat.cast_nonneg _))
    (by simpa only [pow_one] using integrable_truncatedVolume_pow (4*R) 1 (siteLaw critical))
    (ae_of_all _ (reached_card_le_clipped sub))

theorem moving_arm_hellinger_from_disk {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀(R:ℝ),1≤R→∀p:Icc (0:ℝ) 1, |2*(p:ℝ)-1|≤1/2 →
      |sqrt (R^armExponent*euclideanArmProb p R)-sqrt (R^armExponent*diskProb R)| ≤
        C*(|2*(p:ℝ)-1| *R^(91/96:ℝ)):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  let M:ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^2*72*16
  have Mp:0<M:=by
    have A:0<volumeArmConstant K:=zero_lt_one.trans_le (volumeArmConstant_ge_one K)
    dsimp only [M];positivity
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro R r1 p small
  have rp:0<R:=zero_lt_one.trans_le r1
  let u:=2*(p:ℝ)-1
  have m:=integral_truncatedVolume_pow_le_clipped_scale r1 (by norm_num:(1:ℝ)≤4) (by decide:0<1) critical Kp.le
    (fun L h _=>(arms L h).2)
  have moment:(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical) ≤ M*R^(volumeExponent-armExponent):=by
    simpa [M, show (4:ℝ)^2=16 by norm_num] using m
  have diff: (sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2 ≤ 2*u^2*(M*R^(volumeExponent-armExponent)) :=
    (disk_exposure_bound r1 p small).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have a0:0≤R^armExponent:=Real.rpow_nonneg rp.le _
  have f0:0≤R^(91/96:ℝ):=Real.rpow_nonneg rp.le _
  rw [Real.sqrt_mul a0,Real.sqrt_mul a0,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) f0))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt a0,Real.sq_sqrt (mul_pos (by norm_num) Mp).le,mul_pow,sq_abs,sq_abs]
  have eq:(R^(91/96:ℝ))^2=R^volumeExponent:=by
    rw [←Real.rpow_mul_natCast rp.le];norm_num [volumeExponent]
  have ex:R^armExponent*R^(volumeExponent-armExponent)=R^volumeExponent:=by
    rw [←Real.rpow_add rp];congr 1;ring
  calc R^armExponent*(sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2 ≤ R^armExponent*(2*u^2*(M*R^(volumeExponent-armExponent))):=
        mul_le_mul_of_nonneg_left diff a0
       _ = (2*M)*(u^2*(R^(91/96:ℝ))^2):=by rw [eq,←ex];ring


theorem moving_arm_same_amplitude {ι:Type*}{L:Filter ι}{c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (R:ι→ℝ)(grow:Tendsto R L atTop)(p:ι→Icc (0:ℝ) 1)
    (tilt:Tendsto (fun i=>|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ)) L (𝓝 0)):
    Tendsto (fun i=>(R i)^armExponent*euclideanArmProb (p i) (R i)) L (𝓝 c):=by
  obtain ⟨C,_Cp,H⟩:=moving_arm_hellinger_from_disk cp lim
  let A:=fun i=>(R i)^armExponent*euclideanArmProb (p i) (R i)
  let D:=fun i=>(R i)^armExponent*diskProb (R i)
  have fairLim:Tendsto D L (𝓝 c):=lim.comp grow
  have bound:Tendsto (fun i=>C*(|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ))) L (𝓝 0):=by
    simpa only [mul_zero] using tilt.const_mul C
  have close:Tendsto (fun i=>sqrt (A i)-sqrt (D i)) L (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ bound
    filter_upwards [grow.eventually_ge_atTop (1:ℝ),tilt.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))] with i large small
    apply H _ large
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow large (by norm_num))).trans small.le
  have sum:Tendsto (fun i=>sqrt (A i)) L (𝓝 (sqrt c)):=by
    simpa only [zero_add,sub_add_cancel] using close.add fairLim.sqrt
  have sq:=sum.pow 2
  rw [Real.sq_sqrt cp.le] at sq
  apply sq.congr'
  filter_upwards [grow.eventually_ge_atTop (0:ℝ)] with i hi
  exact Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hi _) (show 0≤euclideanArmProb (p i) (R i) from measureReal_nonneg))

#print axioms moving_arm_same_amplitude

#print axioms disk_arm_reading
#print axioms disk_exposure_bound
#print axioms moving_arm_hellinger_from_disk
end KiwiLean.R404.Triangular.BoardExposure