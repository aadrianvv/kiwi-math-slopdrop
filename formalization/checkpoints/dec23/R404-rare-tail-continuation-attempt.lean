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
import KiwiLean.R404.Dec23CriticalVolumeTailUpper
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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

/-! The same estimate holds, uniformly, for EVERY observable of the stopped
disk exploration. In particular use size, an arbitrary set of finite cluster
masses, boundary contacts, or any finite summary of the one-root trace. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def eventOf {B A:Finset Site}(S:Finset (Leaf B A)):Set Config:=(reading B A) ⁻¹' (S:Set (Leaf B A))

theorem disk_observable_bound {R:ℝ}(leR:1≤R)(S:Finset (Leaf (diskBoard R) {0}))(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1|≤1/2):
    (sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2≤
      2*(2*(p:ℝ)-1)^2*(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical):=by
  have stopped:=hellinger S p small
  dsimp only at stopped
  rw [expected_explored] at stopped
  apply stopped.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub:(diskBoard R:Set Site)⊆latticeBox (4*R):=by
    rw [diskBoard_eq];intro x hx
    change (siteRadius x:ℝ)≤4*R
    linarith only [latticeRadius_le_twice_euclidean x,(show euclideanRadius x<R+1 from hx),leR]
  exact integral_mono_of_nonneg (ae_of_all _ (fun ω=>Nat.cast_nonneg _))
    (by simpa only [pow_one] using integrable_truncatedVolume_pow (4*R) 1 (siteLaw critical))
    (ae_of_all _ (reached_card_le_clipped sub))

theorem all_disk_readouts_from_critical_arm {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀(R:ℝ),1≤R→∀(S:Finset (Leaf (diskBoard R) {0}))(p:Icc (0:ℝ) 1), |2*(p:ℝ)-1|≤1/2 →
      |sqrt (R^armExponent*(siteLaw p).real (eventOf S))-sqrt (R^armExponent*(siteLaw critical).real (eventOf S))| ≤
        C*(|2*(p:ℝ)-1| *R^(91/96:ℝ)):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  let M:ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^2*72*16
  have Mp:0<M:=by
    have A:0<volumeArmConstant K:=zero_lt_one.trans_le (volumeArmConstant_ge_one K)
    dsimp only [M];positivity
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro R r1 S p small
  have rp:0<R:=zero_lt_one.trans_le r1
  let u:=2*(p:ℝ)-1
  have m:=integral_truncatedVolume_pow_le_clipped_scale r1 (by norm_num:(1:ℝ)≤4) (by decide:0<1) critical Kp.le
    (fun L h _=>(arms L h).2)
  have moment:(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical) ≤ M*R^(volumeExponent-armExponent):=by
    simpa [M, show (4:ℝ)^2=16 by norm_num] using m
  have diff: (sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2 ≤ 2*u^2*(M*R^(volumeExponent-armExponent)) :=
    (disk_observable_bound r1 S p small).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have a0:0≤R^armExponent:=Real.rpow_nonneg rp.le _
  have f0:0≤R^(91/96:ℝ):=Real.rpow_nonneg rp.le _
  rw [Real.sqrt_mul a0,Real.sqrt_mul a0,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) f0))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt a0,Real.sq_sqrt (mul_pos (by norm_num) Mp).le,mul_pow,sq_abs,sq_abs]
  have eq:(R^(91/96:ℝ))^2=R^volumeExponent:=by
    rw [←Real.rpow_mul_natCast rp.le];norm_num [volumeExponent]
  have ex:R^armExponent*R^(volumeExponent-armExponent)=R^volumeExponent:=by
    rw [←Real.rpow_add rp];congr 1;ring
  calc R^armExponent*(sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2 ≤ R^armExponent*(2*u^2*(M*R^(volumeExponent-armExponent))):=
        mul_le_mul_of_nonneg_left diff a0
       _ = (2*M)*(u^2*(R^(91/96:ℝ))^2):=by rw [eq,←ex];ring



#print axioms disk_observable_bound
#print axioms all_disk_readouts_from_critical_arm
end KiwiLean.R404.Triangular.BoardExposure

/-! An arbitrary (possibly mesh-dependent) collection of finite cluster
sizes is read exactly on no escape from a disk. Both inequalities compare
the original infinite-volume event, not an independent truncated model. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def trueSizes (J:Set ℕ):Set Config:={w|∃m∈J,clusterVolume w=(m:ℕ∞)}
def recorded (R:ℝ)(J:Set ℕ):Finset (Leaf (diskBoard R) {0}):=Finset.univ.filter (fun a=>a.val.card∈J)

theorem stopped_exact_of_no_arm {R:ℝ}{w:Config}(no:¬EuclideanArm R w):
    (reached (diskBoard R) {0} w:Set Site)=originCluster w:=by
  ext x
  constructor
  · intro hx
    obtain ⟨r,rr,v⟩:=mem_reached.mp hx
    have eq:r=0:=Finset.mem_singleton.mp rr;subst r
    exact mem_originCluster_iff_walk.mpr (v.mono inter_subset_left)
  · intro hx
    refine mem_reached.mpr ⟨0,Finset.mem_singleton_self _,?_⟩
    apply (mem_originCluster_iff_walk.mp hx).restrict_of_component
    intro z path
    rw [diskBoard_eq]
    change euclideanRadius z<R+1
    have lt:euclideanRadius z<R:=lt_of_not_ge (fun far=>no ⟨z,mem_originCluster_iff_walk.mpr path,far⟩)
    linarith

theorem read_sizes_no_escape (J:Set ℕ){R:ℝ}{w:Config}(no:¬EuclideanArm R w):
    w∈eventOf (recorded R J) ↔ w∈trueSizes J:=by
  have eq:=stopped_exact_of_no_arm no
  let A:=reached (diskBoard R) {0} w
  have size:clusterVolume w=(A.card:ℕ∞):=by
    change (originCluster w).encard=(A.card:ℕ∞)
    rw [←eq];exact Set.encard_coe_eq_coe_finsetCard _
  change reading (diskBoard R) {0} w∈recorded R J ↔ ∃m∈J,clusterVolume w=(m:ℕ∞)
  simp only [recorded,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro yes;exact ⟨A.card,yes,size⟩
  · rintro ⟨m,hm,hit⟩
    have count:A.card=m:=by exact_mod_cast size.symm.trans hit
    change A.card∈J
    rwa [count]

theorem localization_cost (p:Icc (0:ℝ) 1)(R:ℝ)(J:Set ℕ):
    |(siteLaw p).real (trueSizes J)-(siteLaw p).real (eventOf (recorded R J))|≤euclideanArmProb p R:=by
  let E:={w|EuclideanArm R w}
  let W:=eventOf (recorded R J)
  let F:=trueSizes J
  have a:F⊆W∪E:=by
    intro w h;by_cases arm:EuclideanArm R w
    · exact Or.inr arm
    · exact Or.inl ((read_sizes_no_escape J arm).mpr h)
  have b:W⊆F∪E:=by
    intro w h;by_cases arm:EuclideanArm R w
    · exact Or.inr arm
    · exact Or.inl ((read_sizes_no_escape J arm).mp h)
  have h₁: (siteLaw p).real F≤(siteLaw p).real W+(siteLaw p).real E:=(measureReal_mono a (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h₂: (siteLaw p).real W≤(siteLaw p).real F+(siteLaw p).real E:=(measureReal_mono b (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  change |(siteLaw p).real F-(siteLaw p).real W|≤(siteLaw p).real E
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rare_critical_size {J:Set ℕ}{n:ℕ}(rare:J⊆Ici n):
    (siteLaw critical).real (trueSizes J)≤finiteClusterVolumeTail critical n:=by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨m,hm,hit⟩
  constructor
  · rw [hit];exact_mod_cast (show n≤m from rare hm)
  · rw [hit];exact ENat.natCast_ne_top _

#print axioms stopped_exact_of_no_arm
#print axioms localization_cost
#print axioms rare_critical_size
end KiwiLean.R404.Triangular.BoardExposure

/-! In the log-free scale-zero window the entire rare finite cluster-size
measure agrees to first order, uniformly over even moving arbitrary sets
of sizes, not just intervals. This does not claim nonzero crossover tilts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

private theorem close_mass_of_sqrt {ι:Type*}{L:Filter ι}{A B:ι→ℝ}{K:ℝ}
    (Ap:∀ᶠ i in L,0≤A i)(Bp:∀ᶠ i in L,0≤B i)(bound:∀ᶠ i in L,B i≤K)
    (close:Tendsto (fun i=>sqrt (A i)-sqrt (B i)) L (𝓝 0)):
    Tendsto (fun i=>A i-B i) L (𝓝 0):=by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have H: Tendsto (fun i=>|sqrt (A i)-sqrt (B i)|) L (𝓝 0):=(tendsto_zero_iff_abs_tendsto_zero _).mp close
  have out:Tendsto (fun i=>|sqrt (A i)-sqrt (B i)| *(1+2*sqrt K)) L (𝓝 0):=by
    simpa only [zero_mul] using H.mul_const (1+2*sqrt K)
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ out
  filter_upwards [Ap,Bp,bound,H.eventually (eventually_lt_nhds zero_lt_one)] with i a b ub d
  have f:A i-B i=(sqrt (A i)-sqrt (B i))*(sqrt (A i)+sqrt (B i)):=by
    nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b]
  rw [f,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (sqrt (A i)-sqrt (B i)),d,Real.sqrt_le_sqrt ub]) (abs_nonneg _)

theorem rare_finite_size_transport {ι:Type*}{L:Filter ι}{c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (R:ι→ℝ)(grow:Tendsto R L atTop)(p:ι→Icc (0:ℝ) 1)(J:ι→Set ℕ)
    (tilt:Tendsto (fun i=>|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ)) L (𝓝 0))
    {K:ℝ}(rare:∀ᶠ i in L,(R i)^armExponent*(siteLaw critical).real (trueSizes (J i))≤K):
    Tendsto (fun i=>(R i)^armExponent*((siteLaw (p i)).real (trueSizes (J i))-
      (siteLaw critical).real (trueSizes (J i)))) L (𝓝 0):=by
  obtain ⟨C,_Cp,H⟩:=all_disk_readouts_from_critical_arm cp lim
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ap:0<armExponent:=by norm_num [armExponent]
  obtain ⟨T,T1,big⟩:∃T:ℝ,1≤T ∧ (2*(c+1)+1)/ε<T^armExponent:=
    ((eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop ap).eventually_gt_atTop _)).exists
  have Tp:0<T:=zero_lt_one.trans_le T1
  have cap:2*(c+1)+1<ε*T^armExponent:=by simpa only [mul_comm] using (div_lt_iff₀ ep).mp big
  let S:=fun i=>T*R i
  have sg:Tendsto S L atTop:=grow.const_mul_atTop Tp
  have st:Tendsto (fun i=>|2*(p i:ℝ)-1| *(S i)^(91/96:ℝ)) L (𝓝 0):=by
    apply (show Tendsto (fun i=>T^(91/96:ℝ)*(|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ))) L (𝓝 0) from
      by simpa only [mul_zero] using tilt.const_mul (T^(91/96:ℝ))).congr'
    filter_upwards [grow.eventually_ge_atTop (0:ℝ)] with i r0
    rw [show S i=T*R i from rfl,Real.mul_rpow Tp.le r0];ring
  have posArm:=moving_arm_same_amplitude cp lim S sg p st
  have negArm:=lim.comp sg
  let pc:=fun i=>(siteLaw critical).real (eventOf (recorded (S i) (J i)))
  let pp:=fun i=>(siteLaw (p i)).real (eventOf (recorded (S i) (J i)))
  let B:=fun i=>(S i)^armExponent*pc i
  let A:=fun i=>(S i)^armExponent*pp i
  have fa:=posArm.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  have fc:=negArm.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  have Bnd:∀ᶠi in L,B i≤T^armExponent*K+(c+1):=by
    filter_upwards [fc,rare,grow.eventually_ge_atTop (0:ℝ)] with i h hK r0
    have sc:(S i)^armExponent=T^armExponent*(R i)^armExponent:=Real.mul_rpow Tp.le r0
    have s0:=Real.rpow_nonneg (mul_nonneg Tp.le r0) armExponent
    have er:=abs_le.mp (localization_cost critical (S i) (J i))
    have obs:pc i ≤ (siteLaw critical).real (trueSizes (J i))+diskProb (S i):=by
      change _≤_+euclideanArmProb critical _;dsimp only [pc];linarith only [er.1]
    calc B i≤(S i)^armExponent*((siteLaw critical).real (trueSizes (J i))+diskProb (S i)):=mul_le_mul_of_nonneg_left obs s0
         _≤T^armExponent*K+(c+1):=by
            rw [mul_add];apply add_le_add _ h.le
            rw [sc,mul_assoc];exact mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg Tp.le _)
  have diff:Tendsto (fun i=>sqrt (A i)-sqrt (B i)) L (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _
      (show Tendsto (fun i=>C*(|2*(p i:ℝ)-1| *(S i)^(91/96:ℝ))) L (𝓝 0) from by simpa only [mul_zero] using st.const_mul C)
    filter_upwards [st.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),sg.eventually_ge_atTop (1:ℝ)] with i small large
    apply H _ large (recorded (S i) (J i))
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow large (by norm_num))).trans small.le
  have G0 (f:ι→ℝ)(hn:∀i,0≤f i):∀ᶠ i in L,0≤(S i)^armExponent*f i:=by
    filter_upwards [sg.eventually_ge_atTop (0:ℝ)] with i si
    exact mul_nonneg (Real.rpow_nonneg si _) (hn i)
  have tiny:∀ᶠ i in L,|A i-B i|<1:=
    ((tendsto_zero_iff_abs_tendsto_zero _).mp (close_mass_of_sqrt (G0 pp (fun _=>measureReal_nonneg)) (G0 pc (fun _=>measureReal_nonneg)) Bnd diff)).eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [tiny,fa,fc,grow.eventually_ge_atTop (0:ℝ)] with i one escp escc r0
  let a:=(siteLaw (p i)).real (trueSizes (J i))
  let b:=(siteLaw critical).real (trueSizes (J i))
  let scale:=(S i)^armExponent
  have sf:0≤scale:=Real.rpow_nonneg (mul_nonneg Tp.le r0) _
  have ep₁:scale*|a-pp i|≤c+1:=(mul_le_mul_of_nonneg_left (localization_cost (p i) (S i) (J i)) sf).trans escp.le
  have ep₂:scale*|pc i-b|≤c+1:=by
    rw [abs_sub_comm];exact (mul_le_mul_of_nonneg_left (localization_cost critical (S i) (J i)) sf).trans escc.le
  have center:scale*|pp i-pc i|≤1:=by
    rw [←abs_of_nonneg sf,←abs_mul,mul_sub];exact one.le
  have tri:|a-b|≤|a-pp i|+|pp i-pc i|+|pc i-b|:=
    (abs_sub_le a (pc i) b).trans (add_le_add (abs_sub_le a (pp i) (pc i)) le_rfl)
  have all:scale*|a-b|≤2*(c+1)+1:=by
    have t:=mul_le_mul_of_nonneg_left tri sf
    rw [mul_add,mul_add] at t
    linarith only [t,ep₁,ep₂,center]
  have changeScale:scale=T^armExponent*(R i)^armExponent:=Real.mul_rpow Tp.le r0
  rw [changeScale,mul_assoc] at all
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Real.rpow_nonneg r0 _)]
  exact (lt_of_mul_lt_mul_left (all.trans_lt (cap.trans_eq (mul_comm _ _))) (Real.rpow_nonneg Tp.le _))

#print axioms rare_finite_size_transport
end KiwiLean.R404.Triangular.BoardExposure

/-! Genuine total-variation comparison of the entire finite high-volume tail,
on the log-free scale-zero window, not only an individual interval. The only
external mathematical input is the sharp critical Euclidean one-arm limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RecordCross
open scoped ENNReal Classical Topology BigOperators

theorem finite_tail_at_moving_sets {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(J:ℕ→Set ℕ)(ge:∀n,J n⊆Ici n)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*((siteLaw (p n)).real (trueSizes (J n))-
      (siteLaw critical).real (trueSizes (J n)))) atTop (𝓝 0):=by
  let R(n:ℕ):ℝ:=(n:ℝ)^(48/91:ℝ)
  have rg:Tendsto R atTop atTop:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<48/91)).comp tendsto_natCast_atTop_atTop
  have dose(n:ℕ):(R n)^(91/96:ℝ)=sqrt n:=by
    rw [show R n=(n:ℝ)^(48/91:ℝ) from rfl,←Real.rpow_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
    norm_num
  have weight(n:ℕ):(R n)^armExponent=(n:ℝ)^(5/91:ℝ):=by
    rw [show R n=(n:ℝ)^(48/91:ℝ) from rfl,←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;norm_num [armExponent]
  have tilt:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *(R n)^(91/96:ℝ)) atTop (𝓝 0):=by simpa only [dose] using small
  obtain ⟨K,_Kp,bound⟩:=critical_finite_tail_upper_from_disk cp lim
  have rare:∀ᶠn:ℕ in atTop,(R n)^armExponent*(siteLaw critical).real (trueSizes (J n))≤K:=by
    filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with n raw np
    rw [weight]
    have n0:0<(n:ℝ):=Nat.cast_pos.mpr np
    calc _≤(n:ℝ)^(5/91:ℝ)*(K*(n:ℝ)^(-(5/91:ℝ))):=
            mul_le_mul_of_nonneg_left ((rare_critical_size (ge n)).trans raw) (Real.rpow_nonneg n0.le _)
         _=K:=by rw [Real.rpow_neg n0.le];field_simp [(Real.rpow_pos_of_pos n0 (5/91:ℝ)).ne']
  simpa only [weight] using rare_finite_size_transport cp lim R rg p J tilt rare

theorem uniform_tail_total_variation {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,∀J:Set ℕ,J⊆Ici n→
      (n:ℝ)^(5/91:ℝ)*|(siteLaw (p n)).real (trueSizes J)-(siteLaw critical).real (trueSizes J)|<ε:=by
  intro ε ep
  let cost(n:ℕ)(J:Set ℕ):ℝ:=(n:ℝ)^(5/91:ℝ)*|(siteLaw (p n)).real (trueSizes J)-(siteLaw critical).real (trueSizes J)|
  let bad(n:ℕ):Prop:=∃J:Set ℕ,J⊆Ici n ∧ ε≤cost n J
  let witness(n:ℕ):Set ℕ:=if h:bad n then Classical.choose h else ∅
  have legal(n:ℕ):witness n⊆Ici n:=by
    by_cases h:bad n
    · change (if h:bad n then Classical.choose h else ∅)⊆Ici n
      rw [dite_eq_left h];exact (Classical.choose_spec h).1
    · change (if h:bad n then Classical.choose h else ∅)⊆Ici n
      rw [dite_eq_right h];exact empty_subset _
  have law:=finite_tail_at_moving_sets cp lim p witness legal small
  filter_upwards [((tendsto_zero_iff_abs_tendsto_zero _).mp law).eventually (eventually_lt_nhds ep)] with n ok
  have cheap:cost n (witness n)<ε:=by
    simpa only [cost,Function.comp_apply,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (5/91:ℝ))] using ok
  intro J ge
  by_contra! h
  have fail:bad n:=⟨J,ge,h⟩
  have witnessEq:witness n=Classical.choose fail:=by unfold witness;rw [dite_eq_left fail]
  rw [witnessEq] at cheap
  exact (not_le_of_gt cheap) (Classical.choose_spec fail).2

#print axioms finite_tail_at_moving_sets
#print axioms uniform_tail_total_variation
end KiwiLean.R404.Triangular.BoardExposure

/-! In a physical strip, a site found by exploration from the left side has
an ordinary translated arm to that side. The critical expected explored
area is O((h+1)(w+1)^(1-5/48)), without any near-critical input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem expectation_by_sites (B A:Finset Site):
    ∑a:Leaf B A,fair a*(a.val.card:ℝ) =
      ∑x∈B,(siteLaw critical).real {ω|x∈reached B A ω}:=by
  let F(x:Site):Finset (Leaf B A):=Finset.univ.filter (fun a=>x∈a.val)
  have incl(a:Leaf B A):a.val⊆B:=by
    obtain ⟨ω,h⟩:=a.property;rw [←h];exact reached_sub_board _ _ _
  have one(a:Leaf B A):fair a*(a.val.card:ℝ)=∑x∈B,if x∈a.val then fair a else 0:=by
    rw [←Finset.sum_filter]
    have eq:B.filter (·∈a.val)=a.val:=by
      ext z;exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨incl a hz,hz⟩⟩
    rw [eq];simp [mul_comm]
  have site(x:Site):(∑a:Leaf B A,if x∈a.val then fair a else 0)=(siteLaw critical).real {ω|x∈reached B A ω}:=by
    rw [←Finset.sum_filter]
    change (∑a∈F x,(siteLaw critical).real (atom a))=_
    rw [mass_sum]
    congr 1;ext ω
    change reading B A ω∈F x ↔ x∈reached B A ω
    simp [F,reading]
  calc _=∑a:Leaf B A,∑x∈B,if x∈a.val then fair a else 0:=Finset.sum_congr rfl (fun a _=>one a)
       _=∑x∈B,∑a:Leaf B A,if x∈a.val then fair a else 0:=Finset.sum_comm
       _=_:=Finset.sum_congr rfl (fun x _=>site x)

def coord (p:ℕ×ℕ):Site:=((p.1:ℤ),(p.2:ℤ))
def rectBoard (w h:ℕ):Finset Site:=((Finset.range (w+1))×ˢ(Finset.range (h+1))).image coord
def leftBoard (w h:ℕ):Finset Site:=(rectBoard w h).filter (fun z=>z.1=0)

theorem rectBoard_eq (w h:ℕ):(rectBoard w h:Set Site)=axisRectangle 0 0 w h:=by
  ext z
  change z∈rectBoard w h ↔ (0≤z.1 ∧ z.1≤0+(w:ℤ)) ∧ (0≤z.2 ∧ z.2≤0+(h:ℤ))
  constructor
  · intro hz;obtain ⟨⟨a,b⟩,mem,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨aa,bb⟩:=Finset.mem_product.mp mem
    have ax:=Finset.mem_range.mp aa;have byy:=Finset.mem_range.mp bb
    change (0≤(a:ℤ) ∧ (a:ℤ)≤0+(w:ℤ)) ∧ (0≤(b:ℤ) ∧ (b:ℤ)≤0+(h:ℤ));omega
  · rintro ⟨⟨x0,xw⟩,⟨y0,yh⟩⟩
    refine Finset.mem_image.mpr ⟨(z.1.toNat,z.2.toNat),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    exact Prod.ext (Int.toNat_of_nonneg x0) (Int.toNat_of_nonneg y0)

def across (w h:ℕ):Finset (Leaf (rectBoard w h) (leftBoard w h)):=Finset.univ.filter (fun a=>∃x∈a.val,x.1=w)

theorem across_eq (w h:ℕ):
    (reading (rectBoard w h) (leftBoard w h)) ⁻¹' (across w h:Set (Leaf (rectBoard w h) (leftBoard w h)))=
    horizontalRect 0 0 w h:=by
  ext ω
  change reading (rectBoard w h) (leftBoard w h) ω∈across w h ↔ _
  simp only [across,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,zw⟩
    obtain ⟨x,xt,walk⟩:=mem_reached.mp hz
    rw [rectBoard_eq] at walk
    exact ⟨x,z,(Finset.mem_filter.mp xt).2,by simpa only [zero_add] using zw,walk⟩
  · rintro ⟨x,z,x0,zw,walk⟩
    refine ⟨z,mem_reached.mpr ⟨x,Finset.mem_filter.mpr ⟨?_,x0⟩,?_⟩,by simpa only [zero_add] using zw⟩
    · change x∈(rectBoard w h:Set Site);rw [rectBoard_eq];exact walk.1.2
    · rwa [rectBoard_eq]

theorem reached_column_arm {w h a b:ℕ}:
    {ω|coord (a,b)∈reached (rectBoard w h) (leftBoard w h) ω}⊆fullPlaneArm (coord (a,b)) a:=by
  rintro ω hw
  obtain ⟨z,zz,path⟩:=mem_reached.mp hw
  have zero:z.1=0:=(Finset.mem_filter.mp zz).2
  refine ⟨z,?_,path.symm.mono inter_subset_left⟩
  change a≤max (z.1-(a:ℤ)).natAbs (z.2-(b:ℤ)).natAbs
  rw [zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast]
  exact le_max_left _ _

theorem side_power_sum (N:ℕ):
    ∑j∈Finset.range N,((j+1:ℕ):ℝ)^(-armExponent) ≤ (N:ℝ)^(1-armExponent)/(1-armExponent):=by
  let e:=1-armExponent
  have ep:0<e:=by norm_num [e,armExponent]
  have e1:e≤1:=by norm_num [e,armExponent]
  have inc(j:ℕ):e*((j+1:ℕ):ℝ)^(-armExponent)≤((j+1:ℕ):ℝ)^e-(j:ℝ)^e:=by
    let x:ℝ:=(j+1:ℕ)
    have xp:0<x:=by dsimp only [x];positivity
    have x1:1≤x:=by dsimp only [x];exact_mod_cast (show 1≤j+1 by omega)
    have lo:-1≤ -(1/x):=by
      have h:(1:ℝ)/x≤1:=(div_le_iff₀ xp).mpr (by simpa using x1)
      linarith
    have b:=Real.rpow_one_add_le_one_add_mul_self lo ep.le e1
    have eq:1+ -(1/x)=(j:ℝ)/x:=by dsimp only [x];push_cast;field_simp;ring
    rw [eq,Real.div_rpow (Nat.cast_nonneg _) xp.le] at b
    have C: (j:ℝ)^e ≤ (1+e * -(1/x))*x^e:=(div_le_iff₀ (Real.rpow_pos_of_pos xp _)).mp b
    have factor:x^(-armExponent)=x^e/x:=by
      rw [show -armExponent=e-1 by dsimp only [e];ring,Real.rpow_sub xp,Real.rpow_one]
    change e*x^(-armExponent)≤x^e-(j:ℝ)^e
    rw [factor];nlinarith only [C]
  apply (le_div_iff₀ ep).mpr
  rw [mul_comm,Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.range N) (fun j _=>inc j)).trans
  have telescoping:(∑j∈Finset.range N,(((j+1:ℕ):ℝ)^e-(j:ℝ)^e))=(N:ℝ)^e-(0:ℝ)^e:=by
    induction N with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih];ring
  rw [telescoping,Real.zero_rpow ep.ne',sub_zero]

#print axioms expectation_by_sites
#print axioms across_eq
#print axioms reached_column_arm
end KiwiLean.R404.Triangular.BoardExposure

noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem side_susceptibility {K:ℝ}(kp:0<K)
    (arms:∀r:ℕ,0<r→(siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω}≤K*(r:ℝ)^(-armExponent)):
    ∃M:ℝ,0<M ∧ ∀s:ℕ,1≤s→let w:=803*s
      ∑a:Leaf (rectBoard w s) (leftBoard w s),fair a*(a.val.card:ℝ)≤ M*(s:ℝ)^(volumeExponent):=by
  let e:=1-armExponent
  have ep:0<e:=by norm_num [e,armExponent]
  have ap:0<armExponent:=by norm_num [armExponent]
  let C:=max 1 K*2^armExponent
  have C1:1≤C:=(by simpa only [one_mul] using mul_le_mul (le_max_left 1 K)
      (Real.one_le_rpow (by norm_num:(1:ℝ)≤2) ap.le) zero_le_one (le_trans zero_le_one (le_max_left 1 K)))
  let M:=2*C*(804:ℝ)^e/e
  refine ⟨M,div_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le C1)) (Real.rpow_pos_of_pos (by norm_num) _)) ep,?_⟩
  intro s s1 w
  have ns:0<(s:ℝ):=by exact_mod_cast s1
  let B:=rectBoard w s
  let A:=leftBoard w s
  let mass(x:Site):ℝ:=(siteLaw critical).real {ω|x∈reached B A ω}
  have pay(a b:ℕ):mass (coord (a,b))≤C*((a+1:ℕ):ℝ)^(-armExponent):=by
    rcases Nat.eq_zero_or_pos a with eq|pos
    · subst a;simpa only [Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one] using (show mass (coord (0,b))≤C from (show mass (coord (0,b))≤1 from measureReal_le_one).trans C1)
    have fd:mass (coord (a,b))≤(siteLaw critical).real (fullPlaneArm (coord (a,b)) a):=measureReal_mono reached_column_arm (measure_ne_top _ _)
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius pos] at fd
    have aa:0<(a:ℝ):=Nat.cast_pos.mpr pos
    have inv:((a:ℝ)+1)^armExponent≤2^armExponent*(a:ℝ)^armExponent:=by
      rw [←Real.mul_rpow (by norm_num:(0:ℝ)≤2) aa.le]
      apply Real.rpow_le_rpow (by positivity) _ ap.le
      have g:(1:ℝ)≤a:=by exact_mod_cast pos
      linarith
    have order:=fd.trans (arms a pos)
    rw [Real.rpow_neg aa.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos aa _)] at order
    rw [Nat.cast_add_one,Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    calc _≤mass (coord (a,b))*(2^armExponent*(a:ℝ)^armExponent):=
            mul_le_mul_of_nonneg_left inv (show 0≤mass _ from measureReal_nonneg)
         _=(mass (coord (a,b))*(a:ℝ)^armExponent)*2^armExponent:=by ring
         _≤C:=mul_le_mul_of_nonneg_right (order.trans (le_max_right _ _)) (Real.rpow_nonneg (by norm_num) _)
  rw [expectation_by_sites]
  change ∑x∈B,mass x ≤ M*(s:ℝ)^volumeExponent
  have eq:∑x∈B,mass x = ∑q∈((Finset.range (w+1))×ˢ(Finset.range (s+1))),mass (coord q):=by
    apply Finset.sum_image;intro x _ y _ same
    apply Prod.ext
    · exact_mod_cast congrArg Prod.fst same
    · exact_mod_cast congrArg Prod.snd same
  rw [eq,Finset.sum_product]
  have total: (∑a∈Finset.range (w+1),∑b∈Finset.range (s+1),mass (coord (a,b))) ≤
      ((s+1:ℕ):ℝ)*C*((w+1:ℕ):ℝ)^e/e:=by
    calc _≤∑a∈Finset.range (w+1),∑_b∈Finset.range (s+1),C*((a+1:ℕ):ℝ)^(-armExponent):=
            Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>pay a b))
         _=(((s+1:ℕ):ℝ)*C)*(∑a∈Finset.range (w+1),((a+1:ℕ):ℝ)^(-armExponent)):=by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,Finset.mul_sum]
         _≤(((s+1:ℕ):ℝ)*C)*(((w+1:ℕ):ℝ)^e/e):=
            mul_le_mul_of_nonneg_left (side_power_sum (w+1)) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans C1))
         _=_:=by ring
  apply total.trans
  have width:((w+1:ℕ):ℝ)≤804*(s:ℝ):=by dsimp only [w];push_cast;have hi:(1:ℝ)≤s:=by exact_mod_cast s1
                                               linarith
  have height:((s+1:ℕ):ℝ)≤2*(s:ℝ):=by push_cast;have hi:(1:ℝ)≤s:=by exact_mod_cast s1
                                             linarith
  have wx:=Real.rpow_le_rpow (Nat.cast_nonneg (w+1)) width ep.le
  calc _≤(2*(s:ℝ)*C)*(804*(s:ℝ))^e/e:=by gcongr;exact zero_le_one.trans C1
       _=M*(s:ℝ)^volumeExponent:=by
          rw [Real.mul_rpow (by norm_num:(0:ℝ)≤804) ns.le]
          have ex:(s:ℝ)*(s:ℝ)^e=(s:ℝ)^volumeExponent:=by
            conv_lhs=>lhs;rw [←Real.rpow_one (s:ℝ)]
            rw [←Real.rpow_add ns];congr 1;norm_num [e,armExponent,volumeExponent]
          dsimp only [M];rw [←ex];ring

#print axioms side_susceptibility
end KiwiLean.R404.Triangular.BoardExposure

/-! Genuine moving RSW in the log-free scale-zero window, for BOTH site
colors and all smaller scales on the actual triangular board. This uses
only the critical one-arm limit and the unconditional true critical strip
bound, not any near-critical separation or clock input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem strip_hellinger_from_disk {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀s:ℕ,1≤s→∀p:Icc (0:ℝ) 1, |2*(p:ℝ)-1|≤1/2 →
      let X:=horizontalRect 0 0 (803*s) s
      |sqrt ((siteLaw p).real X)-sqrt ((siteLaw critical).real X)|≤C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)):=by
  obtain ⟨K,_k,kp,_bp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  obtain ⟨M,mp,sus⟩:=side_susceptibility kp (fun r rp=>(arms r rp).2)
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro s s1 p small X
  have H:=hellinger (across (803*s) s) p small
  dsimp only at H
  rw [across_eq] at H
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_pos (by norm_num) mp).le,mul_pow,sq_abs,←Real.rpow_mul_natCast (Nat.cast_nonneg s)]
  have scale:((91/96:ℝ)*↑(2:ℕ))=volumeExponent:=by norm_num [volumeExponent]
  rw [scale]
  exact H.trans ((mul_le_mul_of_nonneg_left (sus s s1) (by positivity)).trans_eq (by ring))

theorem log_free_two_color_strip_windows {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃e q:ℝ,0<e ∧ 0<q ∧ ∀m:ℕ,1≤m→∀p:Icc (0:ℝ) 1,|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e →
      RectPivotal.StripWindow p q m ∧ RectPivotal.StripWindow (unitInterval.symm p) q m:=by
  obtain ⟨C,Cp,H⟩:=strip_hellinger_from_disk cp lim
  obtain ⟨v,vp,fair⟩:=record_full_strip_bound
  let e:=min (1/2:ℝ) (sqrt v/(2*C))
  have ep:0<e:=lt_min (by norm_num) (div_pos (sqrt_pos.mpr vp) (by positivity))
  have q:0<v/4:=by positivity
  have one (m:ℕ)(hm:1≤m)(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e):RectPivotal.StripWindow p (v/4) m:=by
    refine ⟨q,?_⟩
    intro s sp sm
    have ms:1≤(m:ℝ)^(91/96:ℝ):=Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
    have bias:|2*(p:ℝ)-1|≤1/2:=(le_mul_of_one_le_right (abs_nonneg _) ms).trans (small.trans (min_le_left _ _))
    have win:|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)≤e:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast sm) (by norm_num : (0:ℝ)≤91/96)) (abs_nonneg _)).trans small
    let X:=horizontalRect 0 0 (803*s) s
    have err:=abs_le.mp (H s sp p bias)
    have f: sqrt v≤sqrt ((siteLaw critical).real X):=Real.sqrt_le_sqrt (fair s sp)
    have pay:C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ))≤sqrt v/2:=by
      have hh:=(le_div_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) Cp)).mp (win.trans (min_le_right _ _))
      linarith
    have lower:sqrt v/2≤sqrt ((siteLaw p).real X):=by linarith only [f,err.1,pay]
    have squared:=(sq_le_sq₀ (half_nonneg (sqrt_nonneg v)) (sqrt_nonneg _)).mpr lower
    rw [Real.sq_sqrt (show 0≤(siteLaw p).real X from measureReal_nonneg)] at squared
    nlinarith only [squared,Real.sq_sqrt vp.le]
  refine ⟨e,v/4,ep,q,?_⟩
  intro m hm p small
  refine ⟨one m hm p small,one m hm _ ?_⟩
  change |2*(1-(p:ℝ))-1| *(m:ℝ)^(91/96:ℝ)≤e
  rwa [show 2*(1-(p:ℝ))-1= -(2*(p:ℝ)-1) by ring,abs_neg]

#print axioms strip_hellinger_from_disk
#print axioms log_free_two_color_strip_windows
end KiwiLean.R404.Triangular.BoardExposure