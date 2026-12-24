import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R398.CrosscutWalkScan
import KiwiLean.R404.TriangularReservoirScale
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KiwiLean.R404.TriangularCylinderHarris
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.RSWCorner
import KiwiLean.R404.TriangularCylinderCalculus
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularRepresentativeExistence
import KiwiLean.R404.TriangularClosedCrossingBlocks
import Mathlib.Analysis.Complex.ExponentialBounds
import KiwiLean.R404.TriangularRectPivotalPaths
import KiwiLean.R404.TriangularRectRusso
import KiwiLean.R404.Dec23GPSLocalTileFacts
import Mathlib.Analysis.Convex.PathConnected
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import Mathlib.MeasureTheory.Measure.Portmanteau
import KiwiLean.R404.Dec23GPSSharpRate
import KiwiLean.R404.Dec23GPSCofinalCutoffs
import KiwiLean.R404.Dec23GPSQuadComparison
import KiwiLean.R404.TriangularGridOrient
import KiwiLean.R404.Dec23GPSPhysicalDilation
import KiwiLean.R404.TriangularArmTranslation
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Clock
open KiwiLean.R398.Arm
def neighbor : Fin 6 → Site := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem neighbor_adjacent (i : Fin 6) : adjacent 0 (neighbor i) := by
  fin_cases i <;> norm_num [neighbor,adjacent]

def parityColor (first : Bool) (i : Fin 4) : Bool :=
  if i.val % 2 = 0 then first else !first

structure Threads (ω : Config) (target : Set Site) where
  direction : Fin 4 → Fin 6
  ordered : StrictMono direction
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x ∈ region i, x ≠ 0 ∧ ω x = parityColor first i
  reaches : ∀ i, ∃ t ∈ target, Walk (region i) (neighbor (direction i)) t

def alternating (target : Set Site) : Set Config := {ω | Nonempty (Threads ω target)}

def weight (target : Set Site) : ℝ := (siteLaw critical).real (alternating target)

variable {T S U : Set Site} {ω ν : Config}

theorem alternating_mono (h : S ⊆ T) : alternating S ⊆ alternating T := by
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,?_⟩⟩
  intro i
  obtain ⟨t,ht,w⟩ := A.reaches i
  exact ⟨t,h ht,w⟩

theorem weight_mono (h : S ⊆ T) : weight S ≤ weight T :=
  measureReal_mono (alternating_mono h) (measure_ne_top _ _)

def diskExit (R : ℝ) : Set Site := {s | R ≤ euclideanRadius s}

/-- Unit-square boundary hit at mesh h. Scaling maps the whole closed
Voronoi cell, not just the point at its center. -/
def Sharp (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun R : ℝ => f R * R^(5/4:ℝ)) atTop (𝓝 c)

theorem Sharp.shift {f : ℝ → ℝ} {c : ℝ} (H : Sharp f c) (a : ℝ) :
    Sharp (fun R => f (R+a)) c := by
  have shift : Tendsto (fun R : ℝ => R+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have err : Tendsto (fun R : ℝ => a*(R+a)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp shift).const_mul a
  have ratio : Tendsto (fun R : ℝ => R/(R+a)) atTop (𝓝 1) := by
    have d : Tendsto (fun R : ℝ => 1-a*(R+a)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub err
    refine d.congr' ?_
    filter_upwards [shift.eventually (eventually_gt_atTop (0:ℝ))] with R pos
    change 0 < R+a at pos
    field_simp
    ring
  have ratio' : Tendsto (fun R : ℝ => (R/(R+a))^(5/4:ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p := (5/4:ℝ)) (Or.inl one_ne_zero)
  unfold Sharp at H ⊢
  have p := (H.comp shift).mul ratio'
  rw [mul_one] at p
  refine p.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),shift.eventually (eventually_gt_atTop (0:ℝ))]
    with R rp pos
  change 0 < R+a at pos
  change f (R+a)*(R+a)^(5/4:ℝ)*(R/(R+a))^(5/4:ℝ) = _
  rw [Real.div_rpow rp.le pos.le]
  have h := Real.rpow_pos_of_pos pos (5/4:ℝ)
  field_simp

theorem Sharp.dilate {f : ℝ → ℝ} {c b : ℝ} (H : Sharp f c) (hb : 0 < b) :
    Sharp (fun R => f (b*R)) (c/b^(5/4:ℝ)) := by
  have scale : Tendsto (fun R : ℝ => b*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  unfold Sharp at H ⊢
  refine ((H.comp scale).div_const (b^(5/4:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  change f (b*R)*(b*R)^(5/4:ℝ)/b^(5/4:ℝ) = _
  rw [Real.mul_rpow hb.le rp.le]
  have h := Real.rpow_pos_of_pos hb (5/4:ℝ)
  field_simp

/-- The input disk theorem, with its precise outside mask kept as
a parameter. Only the bounded rim error is needed to change masks. -/
structure DiskInput (T : ℝ → Set Site) (C d : ℝ) : Prop where
  positive : 0 < d
  rim : ∀ᶠ R in atTop, diskExit (R+C) ⊆ T R ∧ T R ⊆ diskExit (R-C)
  asymptotic : Sharp (fun R => weight (T R)) d

variable {T : ℝ → Set Site} {C d : ℝ}

theorem DiskInput.center (h : DiskInput T C d) : Sharp (fun R => weight (diskExit R)) d := by
  have lo := h.asymptotic.shift C
  have hi := h.asymptotic.shift (-C)
  have plus : Tendsto (fun R : ℝ => R+C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have minus : Tendsto (fun R : ℝ => R+(-C)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [plus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
    exact mul_le_mul_of_nonneg_right (weight_mono (by
      simpa only [add_sub_cancel_right] using s.2)) (Real.rpow_nonneg rp.le _)
  filter_upwards [minus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
  exact mul_le_mul_of_nonneg_right (weight_mono (by
    simpa only [neg_add_cancel_right] using s.1)) (Real.rpow_nonneg rp.le _)


end KiwiLean.R404.Triangular.Clock

noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
def rimKey (r:ℕ) (x:Site) : ℤ :=
  if x.2= -(r:ℤ) then x.1+r else if x.1=r then 3*(r:ℤ)+x.2
  else if x.2=r then 5*(r:ℤ)-x.1 else 7*(r:ℤ)-x.2

abbrev MixedWord (j:ℕ) := {w:Fin j→Bool // (∃i,w i=true) ∧ (∃i,w i=false)}

structure RelaxedWitness {j:ℕ} (w:MixedWord j) (s t:ℕ) (ω:Config) where
  rot : Equiv.Perm (Fin j)
  cyclic : ∃k:ℕ,∀i:Fin j,(rot i).val=(i.val+k)%j
  a : Fin j→Site
  x : Fin j→Site
  y : Fin j→Site
  b : Fin j→Site
  first : ∀i,siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1
  last : ∀i,siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t
  order : StrictMono (fun i=>rimKey (2*s+1) (a i+x i))
  path : ∀i,latticeWalkGraph.Walk (x i) (y i)
  simple : ∀i,(path i).IsPath
  disjoint : Pairwise (Disjoint on fun i=>{q:Site|q∈(path i).support})
  colored : ∀i,∀q∈(path i).support,s<siteRadius q ∧ siteRadius q<t ∧ ω q=w.val (rot i)

def relaxedEvent {j:ℕ} (w:MixedWord j) (s t:ℕ) : Set Config := {ω|Nonempty (RelaxedWitness w s t ω)}

def weight {j:ℕ} (p:Icc (0:ℝ) 1) (w:MixedWord j) (s t:ℕ) : ℝ :=
  (siteLaw p).real (relaxedEvent w s t)

def alternatingFour : MixedWord 4 := ⟨![true,false,true,false],⟨0,rfl⟩,⟨1,rfl⟩⟩


end KiwiLean.R404.Triangular.Nolin

/-! Critical lower bound for Nolin's *ordered*, uncolored-endpoint
four arms out of one hexagon. The cyclic order is not discarded
in this direction. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory
open scoped ENNReal Classical Topology BigOperators
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

private def wrap (a b c d:Fin 6) : Fin 4 :=
  if 4≤a.val then 0 else if 4≤b.val then 1 else if 4≤c.val then 2 else if 4≤d.val then 3 else 0

/- On the physical six directions the rhombus midpoint scan starts
at south-west; its order differs from the native angular order only
by cyclic rotation, including when a pair of directions is absent. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem native_order : ∀a b c d:Fin 6,a<b→b<c→c<d→
    ∀i j:Fin 4,i<j →
    rimKey 1 (neighbor (![a,b,c,d] (i+wrap a b c d))) <
    rimKey 1 (neighbor (![a,b,c,d] (j+wrap a b c d))) := by decide

private def turn (k:Fin 4) : Equiv.Perm (Fin 4):=Equiv.addRight k

private theorem turn_cyclic (k:Fin 4) :
    ∃n:ℕ,∀i:Fin 4,((turn k) i).val=(i.val+n)%4 := ⟨k.val,fun _=>rfl⟩

private theorem color_turn : ∀(first:Bool)(i k:Fin 4),
    parityColor first (i+k) = alternatingFour.val (i+(k+(if first then 0 else 1))) := by decide

private theorem near_layer (i:Fin 6):siteRadius (neighbor i)=1 := by fin_cases i <;>rfl

theorem single_disk_subset_alternating_word {t:ℕ} (ht:2≤t) :
    alternating (diskExit (2*(t:ℝ))) ⊆ relaxedEvent alternatingFour 0 t := by
  rintro ω ⟨A⟩
  let k:=wrap (A.direction 0) (A.direction 1) (A.direction 2) (A.direction 3)
  let e:=turn k
  let O:={v:Site|siteRadius v<t}
  have localize (i:Fin 4) :
      ∃u v:Site, adjacent u v ∧ siteRadius u+1=t ∧ siteRadius v=t ∧
        ∃P:latticeWalkGraph.Walk (neighbor (A.direction i)) u,P.IsPath ∧
          ∀q∈P.support,q∈A.region i ∧ siteRadius q<t := by
    obtain ⟨endSite,he,w⟩:=A.reaches i
    have begin:neighbor (A.direction i)∈O := by change siteRadius _<t;rw [near_layer];omega
    have endOut:endSite∉O := by
      intro h
      have hh:siteRadius endSite<t:=h
      have h':(siteRadius endSite:ℝ)<t:=by exact_mod_cast hh
      linarith only [euclideanRadius_le_two_siteRadius endSite,show 2*(t:ℝ)≤euclideanRadius endSite from he,h']
    rcases w.stay_or_first_exit begin with stay|⟨u,v,path,adj,_,out⟩
    · exact (endOut stay.target_mem.2).elim
    have ul:siteRadius u<t:=path.target_mem.2
    have vl:t≤siteRadius v:=le_of_not_gt out
    have step:=adjacent_siteRadius_le adj
    obtain ⟨P,good⟩:=LatticeWalkGraph.walk_with_support path
    exact ⟨u,v,adj,by omega,by omega,P.bypass,P.bypass_isPath,fun q h=>good q (P.support_bypass_subset_support h)⟩
  choose u v edge radU radV P simple good using localize
  let col:=turn (k+(if A.first then 0 else 1))
  have table: A.direction=![A.direction 0,A.direction 1,A.direction 2,A.direction 3] := by ext i;fin_cases i <;>rfl
  have order (i j:Fin 4)(h:i<j):
      rimKey 1 (neighbor (A.direction (e i))) < rimKey 1 (neighbor (A.direction (e j))) := by
    have T:=native_order _ _ _ _ (A.ordered (show (0:Fin 4)<1 by decide))
      (A.ordered (show (1:Fin 4)<2 by decide)) (A.ordered (show (2:Fin 4)<3 by decide)) i j h
    change rimKey 1 (neighbor (A.direction (i+k))) < rimKey 1 (neighbor (A.direction (j+k)))
    simpa only [k,←table] using T
  refine ⟨{
    rot:=col
    cyclic:=turn_cyclic _
    a:=fun _=>0
    x:=fun i=>neighbor (A.direction (e i))
    y:=fun i=>u (e i)
    b:=fun i=>v (e i)
    first:=fun i=>⟨rfl,neighbor_adjacent _,near_layer _⟩
    last:=fun i=>⟨radV _,edge _,radU _⟩
    order:=?_
    path:=fun i=>P (e i)
    simple:=fun i=>simple _
    disjoint:=?_
    colored:=?_ }⟩
  · intro i j h
    simpa only [zero_add,Nat.mul_zero,Nat.zero_add] using order i j h
  · intro i j ne
    exact Set.disjoint_left.mpr fun q hi hj=>Set.disjoint_left.mp (A.disjoint (e.injective.ne ne)) (good _ q hi).1 (good _ q hj).1
  intro i q h
  obtain ⟨reg,low⟩:=good _ q h
  obtain ⟨ne,H⟩:=A.colored _ q reg
  have zero:0<siteRadius q := by
    by_contra! h
    apply ne
    rcases q with ⟨x,y⟩
    change max x.natAbs y.natAbs ≤ 0 at h
    have hxy:=max_le_iff.mp h
    exact Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.1))
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.2))
  exact ⟨zero,low,H.trans (color_turn A.first i k)⟩

theorem critical_ordered_lower_of_disk {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d) :
    ∃a:ℝ,0<a ∧ ∀ᶠ t:ℕ in atTop,
      a ≤ weight critical alternatingFour 0 t*(t:ℝ)^(5/4:ℝ) := by
  have lim:=disk.center.dilate (b:=2) (by norm_num)
  have dn:=disk.positive
  have ap:0<d/(2:ℝ)^(5/4:ℝ):=by positivity
  refine ⟨(d/(2:ℝ)^(5/4:ℝ))/2,half_pos ap,?_⟩
  filter_upwards [(lim.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_nhds (half_lt_self ap)),
    eventually_ge_atTop (2:ℕ)] with t bound ht
  change _ ≤ (siteLaw critical).real (relaxedEvent alternatingFour 0 t)*(t:ℝ)^(5/4:ℝ)
  exact bound.le.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ:=siteLaw critical) (single_disk_subset_alternating_word ht) (measure_ne_top _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

#print axioms single_disk_subset_alternating_word
#print axioms critical_ordered_lower_of_disk
end KiwiLean.R404.Triangular.Nolin
/-! The *upper* correlation-length inequality is a consequence of the
other half of Kesten's characteristic product and the true, ordered
critical four-arm lower, not an assumed power-law length ratio. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

structure ProductUpper (L:Icc (0:ℝ) 1→ℕ) (u₀ A:ℝ) : Prop where
  neighborhood:0<u₀
  cost:0<A
  near:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)| ≤ u₀ →
    |(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p) ≤ A
  far:∃N:ℕ,∀p:Icc (0:ℝ) 1,u₀ < |(p:ℝ)-(critical:ℝ)| → L p ≤ N

theorem upper_characteristic_length {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ A:ℝ} (raw:ProductUpper L u₀ A):
    ∃K:ℝ,0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical →
      (L p:ℝ) ≤ K*|(p:ℝ)-(critical:ℝ)|^(-(4/3:ℝ)) := by
  obtain ⟨c,cp,lo⟩:=critical_ordered_lower_of_disk disk
  obtain ⟨N,hn⟩:=eventually_atTop.mp lo
  obtain ⟨M,far⟩:=raw.far
  let k:ℝ:=max (1+N+M) ((A/c)^(4/3:ℝ))
  have kn:1+(N:ℝ)+M ≤ k:=le_max_left _ _
  have kp:0<k:=(by positivity : 0<1+(N:ℝ)+M).trans_le kn
  refine ⟨k,kp,?_⟩
  intro p pc
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have une:(p:ℝ)≠(critical:ℝ):=fun eq=>pc (Subtype.ext eq)
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr une)
  have d1:δ ≤ 1:=by
    apply abs_le.mpr
    change -1 ≤ (p:ℝ)-1/2 ∧ (p:ℝ)-1/2 ≤ 1
    constructor <;> linarith only [p.property.1,p.property.2]
  have span:1 ≤ δ^(-(4/3:ℝ)):=by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos dp d1 (by norm_num : -(4/3:ℝ) ≤ 0)
  have cheap:k ≤ k*δ^(-(4/3:ℝ)):=le_mul_of_one_le_right kp.le span
  by_cases small:δ ≤ u₀
  · by_cases large:N ≤ L p
    · have h:=raw.near p pc small
      have a:=hn _ large
      have δn:0 ≤ (L p:ℝ):=Nat.cast_nonneg _
      have split:(L p:ℝ)^(5/4:ℝ)*(L p:ℝ)^(3/4:ℝ)=(L p:ℝ)^2 := by
        by_cases zz:L p=0
        · simp only [zz,Nat.cast_zero,Real.zero_rpow (by norm_num : (5/4:ℝ)≠0),zero_mul,zero_pow (by decide : 2≠0)]
        have plus:0<(L p:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero zz
        rw [←Real.rpow_add plus,show (5/4:ℝ)+3/4=2 by norm_num,Real.rpow_two]
      have upper:c*(δ*(L p:ℝ)^(3/4:ℝ)) ≤ A := by
        calc _ ≤ (weight critical alternatingFour 0 (L p)*(L p:ℝ)^(5/4:ℝ))*(δ*(L p:ℝ)^(3/4:ℝ)) :=
                mul_le_mul_of_nonneg_right a (mul_nonneg dp.le (Real.rpow_nonneg δn _))
             _ = δ*(L p:ℝ)^2*weight critical alternatingFour 0 (L p) := by rw [←split];ring
             _ ≤ A := h
      have lim:(L p:ℝ)^(3/4:ℝ) ≤ (A/c)/δ := by
        apply (le_div_iff₀ dp).mpr
        apply (le_div_iff₀ cp).mpr
        nlinarith only [upper]
      have power:=Real.rpow_le_rpow (Real.rpow_nonneg δn _) lim (by norm_num : (0:ℝ)≤4/3)
      rw [←Real.rpow_mul δn,show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one,
        Real.div_rpow (div_pos raw.cost cp).le dp.le,div_eq_mul_inv] at power
      change (L p:ℝ) ≤ k*δ^(-(4/3:ℝ))
      rw [Real.rpow_neg dp.le]
      exact power.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (Real.rpow_nonneg dp.le _)))
    have n: (L p:ℝ) ≤ N:=by exact_mod_cast (lt_of_not_ge large).le
    have MK:(N:ℝ) ≤ k := by linarith only [kn,show (0:ℝ) ≤ (M:ℝ) from Nat.cast_nonneg M]
    exact n.trans (MK.trans cheap)
  have n: (L p:ℝ) ≤ M:=by exact_mod_cast far p (lt_of_not_ge small)
  have MK:(M:ℝ) ≤ k := by linarith only [kn,show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N]
  exact n.trans (MK.trans cheap)

#print axioms upper_characteristic_length
end KiwiLean.R404.Triangular.Nolin

/-! R404: realize all triangular site parameters as threshold maps
of a single independent uniform site array. Provides true monotonicity
at all parameters, without assuming near-critical RSW far beyond
the characteristic length. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.R404.Triangular

def shortcutUniformLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure shortcutUniformLaw := by
  constructor
  rw [shortcutUniformLaw,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) (u : ℝ) : Bool :=
  if u ≤ p.val then true else false

theorem measurable_shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) :
    Measurable (shortcutThresholdBit p) := by
  classical
  exact measurable_const.piecewise measurableSet_Iic measurable_const

theorem shortcutUniformLaw_map_thresholdBit (p : Set.Icc (0 : ℝ) 1) :
    shortcutUniformLaw.map (shortcutThresholdBit p) = bernoulliMeasure true false p := by
  have Hₜ : shortcutThresholdBit p ⁻¹' ({true} : Set Bool) = Iic p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h]
  have H𝒻 : shortcutThresholdBit p ⁻¹' ({false} : Set Bool) = Ioi p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h,lt_of_not_ge]
  have hT : Iic p.val ∩ Icc (0 : ℝ) 1 = Icc 0 p.val := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans p.property.2⟩⟩
  have hF : Ioi p.val ∩ Icc (0 : ℝ) 1 = Ioc p.val 1 := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,p.property.1.trans h.1.le,h.2⟩⟩
  rw [ext_iff_measureReal_singleton]
  intro v
  cases v
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton false),H𝒻]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Ioi,hF,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton true),Hₜ]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Iic,hT,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal p.property.1]

def shortcutUniformProduct : Measure (Site → ℝ) :=
  Measure.infinitePi (fun _ : Site => shortcutUniformLaw)

instance : IsProbabilityMeasure shortcutUniformProduct := by unfold shortcutUniformProduct; infer_instance

def shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) (u : Site → ℝ) : Config :=
  fun i => shortcutThresholdBit p (u i)

theorem measurePreserving_shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (shortcutThresholdConfig p) shortcutUniformProduct (siteLaw p) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_shortcutThresholdBit p).comp (measurable_pi_apply i)),?_⟩
  change (Measure.infinitePi (fun _ : Site => shortcutUniformLaw)).map
    (fun (u : Site → ℝ) (i : Site) => shortcutThresholdBit p (u i)) = siteLaw p
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_shortcutThresholdBit p)]
  simp only [shortcutUniformLaw_map_thresholdBit,siteLaw]

theorem shortcutThresholdConfig_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q) (u : Site → ℝ) :
    colorBelow (shortcutThresholdConfig q u) (shortcutThresholdConfig p u) := by
  intro i hi
  change shortcutThresholdBit p (u i) = true at hi
  have hP : u i ≤ p.val := by
    by_contra hn
    simp [shortcutThresholdBit,hn] at hi
  change shortcutThresholdBit q (u i) = true
  exact ite_eq_left (hP.trans h)

theorem siteLaw_real_mono_of_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A) (hInc : IncreasingColors A) :
    (siteLaw p).real A ≤ (siteLaw q).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hInc hu (shortcutThresholdConfig_increasing h u))

theorem siteLaw_real_antitone_of_decreasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A)
    (hDec : ∀ ⦃old new⦄, old ∈ A → colorBelow old new → new ∈ A) :
    (siteLaw q).real A ≤ (siteLaw p).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hDec hu (shortcutThresholdConfig_increasing h u))

#print axioms siteLaw_real_mono_of_increasing
#print axioms siteLaw_real_antitone_of_decreasing

end KiwiLean.R404.Triangular

open Set MeasureTheory
noncomputable section
namespace KiwiLean.R404.Triangular
def wideClosedRectangle (s : ℕ) : Set Site :=
  Icc (s : ℤ) (2*(s : ℤ)) ×ˢ Icc (-(8*(s : ℤ))) (8*(s : ℤ))

def wideClosedCrossing (s : ℕ) : Set Config :=
  {ω | ∃ u v : Site, u.1 = (s : ℤ) ∧ v.1 = 2*(s : ℤ) ∧
    Walk ({z | ω z = false} ∩ wideClosedRectangle s) u v}


end KiwiLean.R404.Triangular

/-! Genuine finite-size criterion, geometric core. No RSW or continuum input. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm

def easyCross (p:Icc (0:ℝ) 1) (n:ℕ) : ℝ := (siteLaw p).real (horizontalRect 0 0 n (2*n))

theorem horizontal_translate_le (p:Icc (0:ℝ) 1) (x₀ y₀ x y:ℤ)(w h:ℕ) :
    (siteLaw p).real (horizontalRect x₀ y₀ w h) ≤ (siteLaw p).real (horizontalRect x y w h) := by
  let d:Site:=(x-x₀,y-y₀)
  have incl:shiftConfig d ⁻¹' horizontalRect x₀ y₀ w h ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,q⟩
    refine ⟨d+l,d+r,?_,?_,q.add_left d ?_⟩
    · change x-x₀+l.1=x
      omega
    · change x-x₀+r.1=x+(w:ℤ)
      omega
    · intro z hz
      have ha:x₀≤z.1:=hz.2.1.1
      have hb:z.1≤x₀+(w:ℤ):=hz.2.1.2
      have hc:y₀≤z.2:=hz.2.2.1
      have hd:z.2≤y₀+(h:ℤ):=hz.2.2.2
      refine ⟨hz.1,?_⟩
      change (x≤x-x₀+z.1 ∧ x-x₀+z.1≤x+(w:ℤ)) ∧ (y≤y-y₀+z.2 ∧ y-y₀+z.2≤y+(h:ℤ))
      omega
  exact ((measurePreserving_shiftConfig p d).measureReal_preimage
    ((local_horizontalRect x₀ y₀ w h).measurableSet (axisRectangle_finite x₀ y₀ w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono incl (measure_ne_top _ _))

private theorem square_vertical_le_easy (p:Icc (0:ℝ) 1) (x y:ℤ){n:ℕ}(hn:0<n):
    (siteLaw p).real (verticalRect x y n n) ≤ easyCross p n := by
  let A:=horizontalRect y x n n
  have m:MeasurableSet A:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have incl:verticalRect x y n n ⊆ orientConfig true false ⁻¹' A := by
    rintro ω ⟨b,t,hb,ht,q⟩
    refine ⟨orientSite true false b,orientSite true false t,hb,ht,q.orient_of_mapsTo true false ?_⟩
    intro z hz
    refine ⟨?_,hz.2.2,hz.2.1⟩
    change ω (orientSite true false (orientSite true false z))=true
    rw [orientSite_involutive]
    exact hz.1
  apply (measureReal_mono (μ:=siteLaw p) incl (measure_ne_top _ _)).trans
  rw [(measurePreserving_orientConfig true false p).measureReal_preimage m.nullMeasurableSet]
  exact (horizontal_translate_le p y x 0 0 n n).trans (measureReal_mono
    (RectPivotal.crop_horizontal hn le_rfl (by omega : n≤2*n)) (measure_ne_top _ _))

/-- A component traversing a tall slab either stays in one of the
overlapping two smaller slabs, or crosses their shared square vertically. -/
theorem crossing_tall_subset (x y:ℤ){h n:ℕ}(hn:0<n) :
    horizontalRect x y n (h+n) ⊆
      horizontalRect x y n (2*n) ∪ (verticalRect x (y+n) n n ∪ horizontalRect x (y+n) n h) := by
  rintro ω ⟨l,r,hl,hr,q⟩
  let U:=openSites ω ∩ axisRectangle x y n (h+n)
  have walk:Walk U l r:=q
  have confined:Walk (U∩{z|Walk U l z}) l r:=walk.restrict_of_component (fun _ hz=>hz)
  by_cases hi:∃z:Site,Walk U l z ∧ y+2*(n:ℤ)<z.2
  · obtain ⟨z,hz,hhi⟩:=hi
    by_cases low:∃a:Site,Walk U l a ∧ a.2≤y+(n:ℤ)
    · obtain ⟨a,ha,hlow⟩:=low
      obtain ⟨d,t,hd,ht,v⟩:=((walk_reverse ha).trans hz).crosses_row_slab
        (by omega : y+(n:ℤ)<y+(n:ℤ)+n) hlow (by omega : y+(n:ℤ)+n≤z.2)
      right;left
      refine ⟨d,t,hd,ht,?_⟩
      apply v.mono
      intro z k
      exact ⟨k.1.1,k.1.2.1,k.2⟩
    · right;right
      refine ⟨l,r,hl,hr,confined.mono ?_⟩
      intro a k
      have high:¬a.2≤y+(n:ℤ):=fun hlow=>low ⟨a,k.2,hlow⟩
      have top:a.2≤y+((h+n:ℕ):ℤ):=k.1.2.2.2
      exact ⟨k.1.1,k.1.2.1,by change y+(n:ℤ)≤a.2 ∧ a.2≤y+(n:ℤ)+h;omega⟩
  · left
    refine ⟨l,r,hl,hr,confined.mono ?_⟩
    intro z k
    have bound:¬y+2*(n:ℤ)<z.2:=fun hc=>hi ⟨z,k.2,hc⟩
    exact ⟨k.1.1,k.1.2.1,k.1.2.2.1,by change z.2≤y+((2*n:ℕ):ℤ);omega⟩

theorem tall_crossing_bound (p:Icc (0:ℝ) 1){n:ℕ}(hn:0<n)(j:ℕ)(x y:ℤ):
    (siteLaw p).real (horizontalRect x y n ((2+j)*n)) ≤ (2*(j:ℝ)+1)*easyCross p n := by
  induction j generalizing x y with
  | zero => simpa only [Nat.add_zero,Nat.cast_zero,mul_zero,zero_add,one_mul,easyCross] using horizontal_translate_le p x y 0 0 n (2*n)
  | succ j ih =>
    let h:ℕ:=(2+j)*n
    have repl:(2+j.succ)*n=h+n:=by dsimp [h];ring
    have concl:=(measureReal_mono (μ:=siteLaw p) (crossing_tall_subset (h:=h) x y hn) (measure_ne_top _ _)).trans
       ((measureReal_union_le _ _).trans (add_le_add (le_refl _) (measureReal_union_le _ _)))
    rw [repl,Nat.cast_succ]
    have a:(siteLaw p).real (horizontalRect x y n (2*n))≤easyCross p n:=horizontal_translate_le p x y 0 0 _ _
    have b:=square_vertical_le_easy p x (y+n) hn
    have c:=(ih x (y+n))
    change (siteLaw p).real (horizontalRect x (y+n) n h)≤_ at c
    linarith only [concl,a,b,c]

private theorem read_horizontal (x y:ℤ)(w h:ℕ):
    EventReads (axisRectangle_finite x y w h).toFinset (horizontalRect x y w h) := by
  intro ω ν he
  apply propext
  apply local_horizontalRect
  intro z hz
  exact he ((axisRectangle_finite x y w h).mem_toFinset.mpr hz)

/-- Two disjoint full-height slices in a horizontal path; the one-column
separation is essential for their exact site-law independence. -/
theorem easy_cross_square (p:Icc (0:ℝ) 1){n m:ℕ}(hn:0<n)(room:2*n+1≤m)(ht:2*m≤6*n):
    easyCross p m ≤ 81*(easyCross p n)^2 := by
  let d:ℤ:=(n:ℤ)+1
  let A:=horizontalRect 0 0 n (2*m)
  let B:=horizontalRect d 0 n (2*m)
  have pick (x:ℤ)(lo:0≤x)(up:x+(n:ℤ)≤m):horizontalRect 0 0 m (2*m) ⊆ horizontalRect x 0 n (2*m) := by
    rintro ω ⟨l,r,hl,hr,q⟩
    obtain ⟨a,b,ha,hb,v⟩:=q.crosses_coordinate_slab (by omega : x<x+(n:ℤ)) (by omega : l.1≤x) (by omega : x+(n:ℤ)≤r.1)
    refine ⟨a,b,ha,hb,?_⟩
    apply v.mono
    intro z h
    exact ⟨h.1.1,h.2,h.1.2.2⟩
  have sub:horizontalRect 0 0 m (2*m)⊆A∩B:=fun _ h=>⟨pick 0 (by omega) (by omega) h,pick d (by dsimp[d];omega) (by dsimp[d];omega) h⟩
  have off:Disjoint (axisRectangle_finite 0 0 n (2*m)).toFinset (axisRectangle_finite d 0 n (2*m)).toFinset:=by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have a: z.1≤0+(n:ℤ) := ((axisRectangle_finite 0 0 n (2*m)).mem_toFinset.mp ha).1.2
    have b: d≤z.1 := ((axisRectangle_finite d 0 n (2*m)).mem_toFinset.mp hb).1.1
    dsimp[d] at b
    omega
  have est (x:ℤ):(siteLaw p).real (horizontalRect x 0 n (2*m))≤9*easyCross p n:=
    (measureReal_mono (μ:=siteLaw p) (RectPivotal.crop_horizontal hn le_rfl ht) (measure_ne_top _ _)).trans (by
      convert tall_crossing_bound p hn 4 x 0 using 1 ; norm_num)
  apply (measureReal_mono (μ:=siteLaw p) sub (measure_ne_top _ _)).trans
  rw [siteLaw_multiply_of_disjoint_events p off (read_horizontal _ _ _ _) (read_horizontal _ _ _ _)]
  have nonneg:0≤9*easyCross p n:=mul_nonneg (by norm_num) measureReal_nonneg
  have v:=mul_le_mul (est 0) (est d) measureReal_nonneg nonneg
  change _ ≤ 81*easyCross p n^2
  linarith only [v]

#print axioms crossing_tall_subset
#print axioms tall_crossing_bound
#print axioms easy_cross_square
end KiwiLean.R404.Triangular.Nolin
/-! An actual one-scale measurement forces an exponential tail for all
larger rectangles under the same Bernoulli parameter. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm

private def levels (n:ℕ):ℕ→ℕ
  | 0 => n
  | j+1 => 2*levels n j+1

private theorem levels_pos {n:ℕ}(hn:0<n)(j:ℕ):0<levels n j := by
  induction j with
  | zero => exact hn
  | succ j ih => simp only [levels];omega

private theorem levels_add (n j:ℕ):levels n j + 1 = (n+1)*2^j := by
  induction j with
  | zero => simp [levels]
  | succ j ih =>
    simp only [levels,pow_succ]
    nlinarith only [ih]

private theorem dyadic_easy_bound (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n)
    (seed:81*easyCross p n≤exp (-1))(j:ℕ):
    81*easyCross p (levels n j)≤exp (-((2:ℝ)^j)) := by
  induction j with
  | zero => simpa only [levels,pow_zero] using seed
  | succ j ih =>
    let k:=levels n j
    have kp:0<k:=levels_pos hn j
    have a:=easy_cross_square p kp (m:=2*k+1) le_rfl (by omega)
    have nonneg:0≤81*easyCross p k:=mul_nonneg (by norm_num) measureReal_nonneg
    have b: (81*easyCross p k)^2≤exp (-((2:ℝ)^j))^2:=by
      exact pow_le_pow_left₀ nonneg ih 2
    have identity: exp (-((2:ℝ)^j))^2=exp (-((2:ℝ)^(j+1))) := by
      rw [pow_two,←exp_add,pow_succ]
      congr 1
      ring
    change 81*easyCross p (2*k+1)≤_
    rw [←identity]
    nlinarith only [a,b]

/-- Every m ≥ n, not just a dyadic sequence. The constants are
absolute and no independence of crossing events at overlapping scales is used. -/
theorem exponential_above_small_easy (p:Icc (0:ℝ) 1) {n m:ℕ}(hn:0<n)(hm:n≤m)
    (seed:81*easyCross p n≤exp (-1)):
    easyCross p m ≤ exp (-(m:ℝ)/(2*((n:ℝ)+1))) := by
  have den:0<(n:ℝ)+1:=by positivity
  have ratio:1≤((m:ℝ)+1)/((n:ℝ)+1):=by
    apply (le_div_iff₀ den).mpr
    have he:(n:ℝ)≤m:=by exact_mod_cast hm
    linarith
  obtain ⟨j,lo,hi⟩:=exists_nat_pow_near ratio (by norm_num : (1:ℝ)<2)
  let k:=levels n j
  have hp:0<k:=levels_pos hn j
  have hk:((k:ℝ)+1)=((n:ℝ)+1)*(2:ℝ)^j:=by exact_mod_cast levels_add n j
  have h₁:= (le_div_iff₀ den).mp lo
  have h₂:= (div_lt_iff₀ den).mp hi
  rw [pow_succ] at h₂
  have km:k≤m:=by exact_mod_cast (show (k:ℝ)≤m by nlinarith only [h₁,hk])
  have mk:m≤2*k+1:=by exact_mod_cast (show (m:ℝ)≤2*(k:ℝ)+1 by nlinarith only [h₂,hk])
  have hgt:2*m≤6*k:=by omega
  have cropped:easyCross p m ≤ 9*easyCross p k:=
    (measureReal_mono (μ:=siteLaw p) (RectPivotal.crop_horizontal hp km hgt) (measure_ne_top _ _)).trans (by
      convert tall_crossing_bound p hp 4 0 0 using 1 ; norm_num)
  have old:=dyadic_easy_bound p hn seed j
  change 81*easyCross p k≤_ at old
  have pos:0≤easyCross p k:=measureReal_nonneg
  apply (show easyCross p m ≤exp (-((2:ℝ)^j)) by linarith only [cropped,old,pos]).trans
  apply exp_le_exp.mpr
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) den)).mpr
  nlinarith only [h₂]

#print axioms dyadic_easy_bound
#print axioms exponential_above_small_easy
end KiwiLean.R404.Triangular.Nolin
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
def referenceRadius (p : Set.Icc (0:ℝ) 1) : ℝ := |(p:ℝ)-1/2|^(-(4/3:ℝ))

theorem referenceRadius_ge_one (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2) :
    1 ≤ referenceRadius p := by
  have H : 0 < |(p:ℝ)-1/2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have J : |(p:ℝ)-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [p.property.1],by linarith [p.property.2]⟩
  simpa only [referenceRadius,Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos H J (by norm_num : -(4/3:ℝ) ≤ 0)

def OffCriticalCrossingDecay : Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→
    (∀ s:ℕ,0<s→(siteLaw p).real (openHorizontalCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p)))) ∨
    (∀ s:ℕ,0<s→(siteLaw p).real (wideClosedCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p))))


namespace Nolin
def minority (p:Icc (0:ℝ) 1):Icc (0:ℝ) 1 := min p (unitInterval.symm p)
theorem minority_formula (p:Icc (0:ℝ) 1):
    (minority p:ℝ)=1/2-|(p:ℝ)-1/2| := by
  by_cases low:(p:ℝ)≤1/2
  · have cmp:p≤unitInterval.symm p:=by change (p:ℝ)≤1-(p:ℝ);linarith
    rw [minority,min_eq_left cmp,abs_of_nonpos (sub_nonpos.mpr low)]
    ring
  have cmp:unitInterval.symm p≤p:=by change 1-(p:ℝ)≤(p:ℝ);linarith only [lt_of_not_ge low]
  rw [minority,min_eq_right cmp,unitInterval.coe_symm_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge low))]
  ring


end Nolin
end KiwiLean.R404.Triangular

/-! Genuine finite-size criterion in the physical tests of R404. Only one
minority-color crossing near criticality is needed; neither all-radii
exponential decay nor any estimate away from criticality is an input. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Pivotal RectPivotal

private def minorityRegion (n:ℕ):Set Config:=horizontalRect (n:ℤ) (-8*(n:ℤ)) n (16*n)

private theorem open_in_region {n:ℕ}:openHorizontalCrossing n ⊆ minorityRegion n := by
  rintro ω ⟨r,opened⟩
  obtain w:=r.vertices_connected (mem_range_self 0) (mem_range_self (Fin.last (r.length+1)))
  refine ⟨_,_,r.left,by rw [r.right];ring,w.mono ?_⟩
  rintro z h
  obtain ⟨i,rfl⟩:=h
  have box:=r.inside i
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=box
  change _ ≤ (r.path i).1 at h1
  change (r.path i).1 ≤ 2*(n:ℤ) at h2
  change -(3*(n:ℤ)) ≤ (r.path i).2 at h3
  change (r.path i).2 ≤ 3*(n:ℤ) at h4
  refine ⟨opened (mem_range_self i),?_⟩
  change ((n:ℤ) ≤ (r.path i).1 ∧ (r.path i).1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤(r.path i).2 ∧ (r.path i).2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

private theorem closed_in_flipped_region {n:ℕ}:wideClosedCrossing n ⊆ R398.flipColors ⁻¹' minorityRegion n := by
  rintro ω ⟨l,r,hl,hr,w⟩
  refine ⟨_,_,hl,by rw [hr];ring,w.mono ?_⟩
  intro z hz
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hz.2
  change _ ≤ z.1 at h1
  change z.1 ≤ 2*(n:ℤ) at h2
  change -(8*(n:ℤ)) ≤ z.2 at h3
  change z.2 ≤ 8*(n:ℤ) at h4
  refine ⟨by change (!ω z)=true;rw [show ω z=false from hz.1];rfl,?_⟩
  change ((n:ℤ) ≤ z.1 ∧ z.1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤z.2 ∧ z.2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

theorem both_tests_from_easy (p:Icc (0:ℝ) 1) {s:ℕ}(sp:0<s) :
    (siteLaw p).real (openHorizontalCrossing s) ≤ 29*easyCross p s ∧
    (siteLaw p).real (wideClosedCrossing s) ≤ 29*easyCross (unitInterval.symm p) s := by
  have H (q:Icc (0:ℝ) 1):(siteLaw q).real (minorityRegion s) ≤ 29*easyCross q s := by
    convert tall_crossing_bound q sp 14 (s:ℤ) (-8*(s:ℤ)) using 1 <;> norm_num [minorityRegion]
  constructor
  · exact (measureReal_mono open_in_region (measure_ne_top _ _)).trans (H p)
  apply (measureReal_mono (μ:=siteLaw p) closed_in_flipped_region (measure_ne_top _ _)).trans
  have m:MeasurableSet (minorityRegion s):=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  rw [(measurePreserving_flipColors p).measureReal_preimage m.nullMeasurableSet]
  exact H _

private theorem easy_all_sizes (p:Icc (0:ℝ) 1){n:ℕ}(hn:0<n)(seed:81*easyCross p n≤exp (-1))(m:ℕ):
    easyCross p m ≤ exp 1 * exp (-(m:ℝ)/(2*((n:ℝ)+1))) := by
  by_cases hm:n≤m
  · apply (exponential_above_small_easy p hn hm seed).trans
    exact le_mul_of_one_le_left (exp_pos _).le (by simpa only [exp_zero] using exp_le_exp.mpr (by norm_num : (0:ℝ)≤1))
  apply (show easyCross p m≤1 from measureReal_le_one).trans
  rw [←exp_add]
  apply (show 1=exp 0 from exp_zero.symm).le.trans
  apply exp_le_exp.mpr
  have H:(m:ℝ)<n:=by exact_mod_cast lt_of_not_ge hm
  have d:0<2*((n:ℝ)+1):=by positivity
  have c:-(1:ℝ)≤ -(m:ℝ)/(2*((n:ℝ)+1)):=by
    apply (le_div_iff₀ d).mpr
    linarith only [H,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [c]

/-- At just one scale comparable on the upper side to |p-1/2|^{-4/3}
and only near 1/2. This is obtained below from concrete Nolin
(3.1), (7.22), and the Kesten upper product, not an all-scales estimate. -/
def NearEasySeed : Prop :=
  ∃u K:ℝ,0<u ∧ 0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical→|(p:ℝ)-(critical:ℝ)|≤u →
    ∃n:ℕ,0<n ∧ (n:ℝ)+1≤K*referenceRadius p ∧ 81*easyCross (minority p) n≤exp (-1)

theorem easy_seed_all_probabilities (near:NearEasySeed):
    ∃K:ℝ,0<K ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2 →
    ∃n:ℕ,0<n ∧ (n:ℝ)+1≤K*referenceRadius p ∧ 81*easyCross (minority p) n≤exp (-1) := by
  obtain ⟨u,K,up,Kp,H⟩:=near
  let h:=min u (1/4:ℝ)
  have hp:0<h:=lt_min up (by norm_num)
  have hu:h≤u:=min_le_left _ _
  have h4:h≤1/4:=min_le_right _ _
  let q:Icc (0:ℝ) 1:=⟨1/2-h,by constructor <;> linarith⟩
  have gap:|(q:ℝ)-(critical:ℝ)|=h := by
    change |1/2-h-1/2|=h
    rw [show (1:ℝ)/2-h-1/2= -h by ring,abs_neg,abs_of_pos hp]
  have ng:q≠critical:=by intro he;rw[he,sub_self,abs_zero] at gap;linarith
  obtain ⟨N,Np,Nsize,Nsmall⟩:=H q ng (gap.trans_le hu)
  let Z:=max K ((N:ℝ)+1)
  have Zp:0<Z:=Kp.trans_le (le_max_left _ _)
  refine ⟨Z,Zp,?_⟩
  intro p pc
  have notc:p≠critical:=fun he=>pc (by rw [he];rfl)
  have T:=referenceRadius_ge_one p pc
  by_cases close:|(p:ℝ)-(critical:ℝ)|≤u
  · obtain ⟨n,np,sz,small⟩:=H p notc close
    exact ⟨n,np,sz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans T)),small⟩
  have cmp:minority p≤minority q := by
    change (minority p:ℝ)≤(minority q:ℝ)
    rw [minority_formula,minority_formula]
    change |(q:ℝ)-1/2|=h at gap
    change ¬|(p:ℝ)-1/2|≤u at close
    rw [gap]
    linarith only [hu,lt_of_not_ge close]
  have mono:easyCross (minority p) N ≤ easyCross (minority q) N := siteLaw_real_mono_of_increasing cmp
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)) (upper_increasing (upper_horizontalRect 0 0 N (2*N)))
  exact ⟨N,Np,(le_max_right K ((N:ℝ)+1)).trans (le_mul_of_one_le_right Zp.le T),by linarith only [Nsmall,mono]⟩

theorem outside_decay_from_one_measured_scale (near:NearEasySeed):OffCriticalCrossingDecay := by
  obtain ⟨K,Kp,H⟩:=easy_seed_all_probabilities near
  let c:ℝ:=1/(2*K)
  have cp:0<c:=by dsimp[c];positivity
  refine ⟨29*exp 1,c,by positivity,cp,?_⟩
  intro p pc
  obtain ⟨n,np,sz,seed⟩:=H p pc
  have tp:0<referenceRadius p:=zero_lt_one.trans_le (referenceRadius_ge_one p pc)
  have bound (s:ℕ):29*easyCross (minority p) s≤29*exp 1*exp (-(c*((s:ℝ)/referenceRadius p))) := by
    have d:0<2*((n:ℝ)+1):=by positivity
    have lo:=div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) s) d (by linarith only [sz] : 2*((n:ℝ)+1)≤2*(K*referenceRadius p))
    have ident:(s:ℝ)/(2*(K*referenceRadius p))=c*((s:ℝ)/referenceRadius p):=by dsimp[c];ring
    rw [ident] at lo
    have E:=exp_le_exp.mpr (neg_le_neg lo)
    rw [←neg_div] at E
    calc 29*easyCross (minority p) s ≤ 29*(exp 1*exp (-(s:ℝ)/(2*((n:ℝ)+1)))) :=
           mul_le_mul_of_nonneg_left (easy_all_sizes _ np seed s) (by norm_num)
         _ ≤ 29*exp 1*exp (-(c*((s:ℝ)/referenceRadius p))) :=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left E (by positivity)
  rcases le_total p (unitInterval.symm p) with low|high
  · left
    intro s sp
    simpa only [minority,min_eq_left low] using (show (siteLaw p).real (openHorizontalCrossing s)≤_ from
      (both_tests_from_easy p sp).1.trans (by simpa only [minority,min_eq_left low] using bound s))
  · right
    intro s sp
    exact (both_tests_from_easy p sp).2.trans (by simpa only [minority,min_eq_right high] using bound s)

#print axioms both_tests_from_easy
#print axioms easy_seed_all_probabilities
#print axioms outside_decay_from_one_measured_scale
end KiwiLean.R404.Triangular.Nolin
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
def below (ε:ℝ) (p:Icc (0:ℝ) 1) (n:ℕ):Prop :=
  0<n ∧ (siteLaw (minority p)).real (horizontalRect 0 0 n n)≤ε

/-- Totalization on the empty set of crossing tests uses the harmless
value 1. This case is excluded at every noncritical parameter below
by one near-critical witness and actual monotonicity. -/
def crossingLength (ε:ℝ)(p:Icc (0:ℝ) 1):ℕ :=
  if has:∃n,below ε p n then Nat.find has else 1

theorem crossingLength_pos (ε:ℝ)(p:Icc (0:ℝ) 1):0<crossingLength ε p := by
  unfold crossingLength
  split
  next h => exact (Nat.find_spec h).1
  next => decide


end KiwiLean.R404.Triangular.Nolin

/-! Remove the independent off-critical exponential prior. Nolin (3.1)
is the *actual* first failing integer square, not a rescaled proxy.
The only crossing estimate here is (7.22) at that one scale, demanded
just near criticality. The Kesten product is used only on its upper
side. There is no lower characteristic product, off-critical RSW,
off-critical regularity of L, or exponential inequality in the inputs. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

theorem near_seed_of_upper_product {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d)
    {u A:ℝ}(up:0<u)(Ap:0<A) {L:Icc (0:ℝ) 1→ℕ}
    (prod:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
       |(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p)≤A)
    (test:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
        0<L p ∧ easyCross (minority p) (L p)≤1/1000) : NearEasySeed := by
  let L' (p:Icc (0:ℝ) 1):ℕ:=if |(p:ℝ)-(critical:ℝ)|≤u then L p else 0
  have raw:ProductUpper L' u A := by
    refine ⟨up,Ap,?_,0,?_⟩
    · intro p pc gap
      simpa only [L',ite_eq_left gap] using prod p pc gap
    · intro p gap
      change (if |(p:ℝ)-(critical:ℝ)|≤u then L p else 0)≤0
      simp only [ite_eq_right (not_le_of_gt gap),le_rfl]
  obtain ⟨K,Kp,H⟩:=upper_characteristic_length disk raw
  refine ⟨u,K+1,up,by linarith,?_⟩
  intro p pc near
  obtain ⟨np,small⟩:=test p pc near
  have len: (L p:ℝ)≤K*referenceRadius p:=by
    have l:=H p pc
    have e:L' p=L p:=ite_eq_left near
    rw [e,show (critical:ℝ)=1/2 from rfl] at l
    exact l
  have radius:=referenceRadius_ge_one p (fun eq=>pc (Subtype.ext eq))
  refine ⟨L p,np,by linarith only [len,radius],?_⟩
  have estimate:81*(1/1000:ℝ)≤exp (-1):=by
    rw [exp_neg,←one_div]
    apply (le_div_iff₀ (exp_pos 1)).mpr
    linarith only [Real.exp_one_lt_three]
  exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤81)).trans estimate

/-- Literal Nolin (7.22) and the upper side of (7.13)/(Kesten 4.5),
at the same raw crossing length and in just one punctured neighborhood. -/
theorem outside_from_nolin_square_seed {T:ℝ→Set Site}{C d ε u A:ℝ} (disk:DiskInput T C d)
    (up:0<u)(Ap:0<A)
    (prod:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
       |(p:ℝ)-(critical:ℝ)| *(crossingLength ε p:ℝ)^2*
       weight critical alternatingFour 0 (crossingLength ε p)≤A)
    (test:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
        easyCross (minority p) (crossingLength ε p)≤1/1000) : OffCriticalCrossingDecay :=
  outside_decay_from_one_measured_scale (near_seed_of_upper_product disk up Ap prod
    (fun p pc near=>⟨crossingLength_pos ε p,test p pc near⟩))

#print axioms near_seed_of_upper_product
#print axioms outside_from_nolin_square_seed
end KiwiLean.R404.Triangular.Nolin
/-! An actual open pair to opposite horizontal sides and actual
closed pair to the other sides, all rooted at neighbors and avoiding
the undecided site, suffice for rectangular pivotality. No arm-distance
or probability approximation is hidden in this deterministic direction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

/-- A real neighbor-to-side spoke avoiding the center throughout. -/
def ToSide (ω:Config)(color:Bool)(n:ℕ)(x v:Site):Prop :=
  ∃y:Site,adjacent x y ∧
    Walk ({z:Site|z≠x ∧ ω z=color}∩axisRectangle 0 0 n n) y v

def landed (n:ℕ)(x:Site):Set Config :=
  {ω|x∈axisRectangle 0 0 n n ∧ ∃l r b t:Site,
    l.1=0 ∧ r.1=(n:ℤ) ∧ b.2=0 ∧ t.2=(n:ℤ) ∧
    ToSide ω true n x l ∧ ToSide ω true n x r ∧ ToSide ω false n x b ∧ ToSide ω false n x t}

private theorem force_spoke {ω:Config}{color:Bool}{n:ℕ}{x v:Site}(h:ToSide ω color n x v)
    (hx:x∈axisRectangle 0 0 n n):
    Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) x v := by
  obtain ⟨y,e,w⟩:=h
  have p:Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) y v:=by
    apply w.mono
    intro z hz
    exact ⟨(update_of_ne hz.1.1 ..).trans hz.1.2,hz.2⟩
  have first:Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) x x:=
    Walk.refl ⟨update_self ..,hx⟩
  exact (first.tail e p.1).trans p

theorem four_landings_make_pivotal {n:ℕ}(hn:0<n)(x:Site):landed n x⊆{ω|pivotalRect n n x ω} := by
  rintro ω ⟨hx,l,r,b,t,hl,hr,hb,ht,L,R,B,T⟩
  have w:= (walk_reverse (force_spoke L hx)).trans (force_spoke R hx)
  have blk:=(walk_reverse (force_spoke B hx)).trans (force_spoke T hx)
  refine ⟨⟨l,r,hl,by simpa only [zero_add] using hr,w⟩,?_⟩
  rintro ⟨a,d,ha,hd,white⟩
  obtain ⟨z,hz,hz'⟩:=perpendicular_walks_meet hn inter_subset_right inter_subset_right ha hd hb
    (by simpa only [zero_add] using ht) white blk
  have op:(update ω x false) z=true:=hz.target_mem.1
  have cl:(update ω x false) z=false:=hz'.target_mem.1
  exact Bool.false_ne_true (cl.symm.trans op)

#print axioms four_landings_make_pivotal
end KiwiLean.R404.Triangular.Nolin
/-! Genuine count of bulk sites in an actual finite-square pivotal sum.
The supplied lower bound concerns explicitly landed opposite-side spokes,
not a derivative, a correlation length or a postulated sum. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology BigOperators

/-- Distinct actual sites in the middle half of the 4m by 4m rhombus. -/
def island (m:ℕ) : Fin m × Fin m ↪ axisRectangle 0 0 (4*m) (4*m) where
  toFun i := ⟨((m:ℤ)+i.1.val,(m:ℤ)+i.2.val),by
    obtain ⟨i,j⟩:=i
    change (0≤(m:ℤ)+i.val ∧ (m:ℤ)+i.val ≤ 0+((4*m:ℕ):ℤ)) ∧
      (0≤(m:ℤ)+j.val ∧ (m:ℤ)+j.val ≤ 0+((4*m:ℕ):ℤ))
    have ih:=i.isLt
    have jh:=j.isLt
    push_cast
    omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have e:=congrArg Subtype.val h
    change ((m:ℤ)+i.val,(m:ℤ)+j.val)=((m:ℤ)+k.val,(m:ℤ)+l.val) at e
    have h1:=congrArg Prod.fst e
    have h2:=congrArg Prod.snd e
    simp only [add_right_inj,Nat.cast_inj] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem landed_sum_lower (p:Icc (0:ℝ) 1) {m:ℕ}(hm:0<m){b:ℝ}
    (h:∀i:Fin m×Fin m,b*(m:ℝ)^(-(5/4:ℝ)) ≤ (siteLaw p).real (landed (4*m) ((island m i).val))) :
    let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
    b*(m:ℝ)^(3/4:ℝ) ≤ ∑ j : axisRectangle 0 0 (4*m) (4*m), (siteLaw p).real {ω|pivotalRect (4*m) (4*m) j.val ω} := by
  let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
  let f (j : axisRectangle 0 0 (4*m) (4*m)) := (siteLaw p).real {ω|pivotalRect (4*m) (4*m) j.val ω}
  have lo (i:Fin m×Fin m):b*(m:ℝ)^(-(5/4:ℝ))≤f (island m i):=(h i).trans
    (measureReal_mono (four_landings_make_pivotal (by omega : 0<4*m) _) (measure_ne_top _ _))
  have sp:0<(m:ℝ):=by exact_mod_cast hm
  have pow:(m:ℝ)^2*(m:ℝ)^(-(5/4:ℝ))=(m:ℝ)^(3/4:ℝ):=by
    rw [← Real.rpow_natCast (m:ℝ) 2,← Real.rpow_add sp]
    norm_num
  calc b*(m:ℝ)^(3/4:ℝ) = ∑ _i:Fin m×Fin m,b*(m:ℝ)^(-(5/4:ℝ)) := by
         simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
         rw [←pow];ring
       _ ≤ ∑ i:Fin m×Fin m,f (island m i) := Finset.sum_le_sum (fun i _=>lo i)
       _ = ∑ j∈Finset.univ.map (island m),f j := (Finset.sum_map _ _ _).symm
       _ ≤ ∑ j,f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _=>measureReal_nonneg)
#print axioms landed_sum_lower
end KiwiLean.R404.Triangular.Nolin
/-! In a still-nontrivial annular regime, an estimate on four actual
opposite-side landed arms in the central half of a square forces a
small EASY rectangle on the physical length scale. This does not take
a characteristic length, upper/lower Kesten product, or an easy-to-hard
comparison as input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology BigOperators

/-- This lower input on actual landed paths (not pivotal counts)
is required only while there is no small easy crossing. -/
def LandedInGood (a:ℝ)(m₀:ℕ):Prop :=
  ∀(m:ℕ),0<m → m₀≤m → ∀q:Icc (0:ℝ) 1,q<critical →
    (∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) →
    ∀i:Fin m×Fin m,a*(m:ℝ)^(-(5/4:ℝ)) ≤ (siteLaw q).real (landed (4*m) (island m i).val)

theorem good_guard_gives_russo_budget {a:ℝ}{m₀:ℕ} (H:LandedInGood a m₀)
    {m:ℕ}(mp:0<m)(mk:m₀≤m){q:Icc (0:ℝ) 1}(qc:q<critical)
    (good:∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) :
    ((critical:ℝ)-(q:ℝ))* (a*(m:ℝ)^(3/4:ℝ)) ≤ 1 := by
  let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
  obtain ⟨r,⟨qr,rc⟩,eq⟩:=rectRusso_ordered (4*m) (4*m) q critical qc
  have goodr : ∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross r j := by
    intro j jp jm
    have le:easyCross q j≤easyCross r j := siteLaw_real_mono_of_increasing (show q≤r from qr.le)
      ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
      (upper_increasing (upper_horizontalRect 0 0 j (2*j)))
    exact (good j jp jm).trans_le le
  have low := landed_sum_lower r mp (H m mp mk r rc goodr)
  have cq:0≤(critical:ℝ)-(q:ℝ):=sub_nonneg.mpr (le_of_lt (show (q:ℝ)<(critical:ℝ) from qc))
  have lhs := mul_le_mul_of_nonneg_left low cq
  change _ ≤ ((critical:ℝ)-(q:ℝ)) * ∑ i:axisRectangle 0 0 (4*m) (4*m),rectPivotalProbability r (4*m) (4*m) i.val at lhs
  rw [←eq] at lhs
  exact lhs.trans ((sub_le_self _ measureReal_nonneg).trans measureReal_le_one)

/-- The integer side chosen by the differential lower bound, including
the arbitrary cutoff m₀. All four-arm guards were checked at original
site configurations, not at an abstract profile. -/
theorem one_easy_scale_of_landed {a:ℝ}(ap:0<a){m₀:ℕ} (H:LandedInGood a m₀):NearEasySeed := by
  let A:ℝ:=(2/a)^(4/3:ℝ)
  have a2:0<(2:ℝ)/a:=by positivity
  have Ap:0<A:=Real.rpow_pos_of_pos a2 _
  let K:=4*(A+(m₀:ℝ)+2)+1
  have Kp:0<K:=by dsimp[K];positivity
  refine ⟨1,K,by norm_num,Kp,?_⟩
  intro p pc _near
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have gap:(critical:ℝ)-(minority p:ℝ)=δ := by
    rw [minority_formula];change 1/2-(1/2-δ)=δ;ring
  have mc:minority p<critical:=show (minority p:ℝ)<(critical:ℝ) from by linarith only [gap,dp]
  let r:=referenceRadius p
  have rp:1≤r:=referenceRadius_ge_one p (fun e=>pc (Subtype.ext e))
  have rp0:0<r:=zero_lt_one.trans_le rp
  let m:=⌈A*r⌉₊+m₀+1
  have mp:0<m:=by dsimp[m];omega
  have m0:m₀≤m:=by dsimp[m];omega
  have floor:A*r ≤ (m:ℝ) := by
    have t:=Nat.le_ceil (A*r)
    dsimp[m];push_cast;linarith only [t,Nat.cast_nonneg (α:=ℝ) m₀]
  have ceil:(m:ℝ)≤A*r+m₀+2:=by
    have t:=Nat.ceil_lt_add_one (mul_pos Ap rp0).le
    dsimp[m];push_cast;linarith only [t]
  have rhalf:r^(3/4:ℝ)=δ⁻¹:=by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ)=δ⁻¹
    rw [←Real.rpow_mul dp.le];norm_num;rw [Real.rpow_neg dp.le,Real.rpow_one]
  have Ahalf:A^(3/4:ℝ)=2/a:=by
    dsimp[A];rw [←Real.rpow_mul a2.le];norm_num
  have enough:2 ≤ δ*(a*(m:ℝ)^(3/4:ℝ)) := by
    have cut:=Real.rpow_le_rpow (mul_pos Ap rp0).le floor (by norm_num : (0:ℝ)≤3/4)
    rw [Real.mul_rpow Ap.le rp0.le,Ahalf,rhalf] at cut
    calc 2 = δ * (a * ((2 / a) * δ⁻¹)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cut ap.le) dp.le
  have small : ∃n:ℕ,0<n ∧ n≤4*m ∧ easyCross (minority p) n≤1/1000 := by
    by_contra! no
    have budget:=good_guard_gives_russo_budget H mp m0 mc no
    rw [gap] at budget
    linarith only [enough,budget]
  obtain ⟨n,np,nm,ns⟩:=small
  have nm':(n:ℝ)≤4*(m:ℝ):=by exact_mod_cast nm
  have ub:(m:ℝ)≤(A+m₀+2)*r:=by
    have t:((m₀:ℝ)+2)≤((m₀:ℝ)+2)*r:=le_mul_of_one_le_right (by positivity) rp
    nlinarith only [ceil,t]
  have c81:81*(1/1000:ℝ)≤exp (-1):=by
    rw [exp_neg,←one_div];apply (le_div_iff₀ (exp_pos 1)).mpr;linarith only [Real.exp_one_lt_three]
  exact ⟨n,np,by dsimp[K];nlinarith only [nm',ub,rp],
    (mul_le_mul_of_nonneg_left ns (by norm_num : (0:ℝ)≤81)).trans c81⟩

theorem outside_decay_from_landed_bulk {a:ℝ}(ap:0<a){m₀:ℕ}(H:LandedInGood a m₀):OffCriticalCrossingDecay :=
  outside_decay_from_one_measured_scale (one_easy_scale_of_landed ap H)

#print axioms good_guard_gives_russo_budget
#print axioms one_easy_scale_of_landed
#print axioms outside_decay_from_landed_bulk
end KiwiLean.R404.Triangular.Nolin
/-! An arm-separation formulation of the exterior prior. Its only
off-critical geometric input is a comparison of the probability of
four individually landed arms on a still-good board to the ordinary
critical ordered rhombus four-arm event. Neither a characteristic
product, an invented normalization constant, nor a crossing-length
estimate is part of the hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

theorem outside_from_critical_disk_and_landing {T:ℝ→Set Site}{C d:ℝ}(disk:Clock.DiskInput T C d)
    {k:ℝ}(kp:0<k){m₀:ℕ}
    (separate:∀m:ℕ,0<m → m₀≤m → ∀q:Icc (0:ℝ) 1,q<critical →
      (∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) → ∀i:Fin m×Fin m,
      k*weight critical alternatingFour 0 m ≤
        (siteLaw q).real (landed (4*m) (island m i).val)) : OffCriticalCrossingDecay := by
  obtain ⟨a,ap,hm⟩:=critical_ordered_lower_of_disk disk
  obtain ⟨M,lo⟩:=eventually_atTop.1 hm
  refine outside_decay_from_landed_bulk (a:=k*a) (mul_pos kp ap) (m₀:=max m₀ M) ?_
  intro m mp mk q qc good i
  have large:=lo m ((le_max_right m₀ M).trans mk)
  have hpos:0<(m:ℝ):=by exact_mod_cast mp
  rw [←div_le_iff₀ (Real.rpow_pos_of_pos hpos (5/4:ℝ))] at large
  rw [Real.rpow_neg hpos.le]
  have eq:(k*a)*((m:ℝ)^(5/4:ℝ))⁻¹ = k*(a/(m:ℝ)^(5/4:ℝ)):=by ring
  exact eq.le.trans ((mul_le_mul_of_nonneg_left large kp.le).trans (separate m mp ((le_max_left m₀ M).trans mk) q qc good i))

#print axioms outside_from_critical_disk_and_landing
end KiwiLean.R404.Triangular.Nolin
/-! An independent route from one measured near-critical slice to the
entire physical exterior. It requires only a single fixed-quad limit
below one percent at ONE negative normalized bias. It does not assume
finiteness/comparability of any crossing length, lower bulk pivotal
estimate, a weak limit uniform in parameters, or off-critical decay. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

private theorem scale3_seed (p:Icc (0:ℝ) 1) {n:ℕ}(np:0<n)(small:easyCross p n≤1/100):
    81*easyCross p (8*n+7) ≤ exp (-1) := by
  have step (k:ℕ)(kp:0<k){a:ℝ}(_a0:0≤a)(h:81*easyCross p k≤a) : 81*easyCross p (2*k+1)≤a^2 := by
    have old:=easy_cross_square p kp (m:=2*k+1) le_rfl (by omega)
    have nonneg:0≤81*easyCross p k:=mul_nonneg (by norm_num) measureReal_nonneg
    have v:=pow_le_pow_left₀ nonneg h 2
    nlinarith only [old,v]
  have h1:=step n np (a:=81/100) (by norm_num) (by linarith only [small])
  have h2:=step (2*n+1) (by omega) (by positivity) h1
  have h3:=step (2*(2*n+1)+1) (by omega) (by positivity) h2
  rw [show 8*n+7=2*(2*(2*n+1)+1)+1 by omega]
  apply h3.trans
  rw [exp_neg,←one_div];apply (le_div_iff₀ (exp_pos 1)).mpr
  linarith only [Real.exp_one_lt_three]

theorem near_seed_of_one_slice (q:ℕ→Icc (0:ℝ) 1) {lam:ℝ}(lp:0<lam)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤lam)
    (one:∀ᶠ n:ℕ in atTop,easyCross (q n) n≤1/100) : NearEasySeed := by
  obtain ⟨N,hn⟩:=eventually_atTop.1 (rate.and one)
  let A:=lam^(4/3:ℝ)
  have Ap:0<A:=Real.rpow_pos_of_pos lp _
  let K:=8*(A+(N:ℝ)+3)
  have Kp:0<K:=by dsimp[K];positivity
  refine ⟨1,K,by norm_num,Kp,?_⟩
  intro p pc _near
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have gap:(critical:ℝ)-(minority p:ℝ)=δ := by
    rw [minority_formula];change 1/2-(1/2-δ)=δ;ring
  let r:=referenceRadius p
  have rp:1≤r:=referenceRadius_ge_one p (fun e=>pc (Subtype.ext e))
  have rp0:0<r:=zero_lt_one.trans_le rp
  let n:=⌈A*r⌉₊+N+1
  have np:0<n:=by dsimp[n];omega
  have nN:N≤n:=by dsimp[n];omega
  have floor:A*r ≤ (n:ℝ) := by
    have t:=Nat.le_ceil (A*r)
    dsimp[n];push_cast;linarith only [t,Nat.cast_nonneg (α:=ℝ) N]
  have ceil:(n:ℝ)≤A*r+N+2:=by
    have t:=Nat.ceil_lt_add_one (mul_pos Ap rp0).le
    dsimp[n];push_cast;linarith only [t]
  have rhalf:r^(3/4:ℝ)=δ⁻¹:=by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ)=δ⁻¹
    rw [←Real.rpow_mul dp.le];norm_num;rw [Real.rpow_neg dp.le,Real.rpow_one]
  have Ahalf:A^(3/4:ℝ)=lam:=by
    dsimp[A];rw [←Real.rpow_mul lp.le];norm_num
  have enough:lam ≤ δ*(n:ℝ)^(3/4:ℝ) := by
    have cut:=Real.rpow_le_rpow (mul_pos Ap rp0).le floor (by norm_num : (0:ℝ)≤3/4)
    rw [Real.mul_rpow Ap.le rp0.le,Ahalf,rhalf] at cut
    calc lam = δ*(lam*δ⁻¹) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left cut dp.le
  obtain ⟨cost,low⟩:=hn n nN
  have npos:0<(n:ℝ):=by exact_mod_cast np
  have cm:minority p ≤ q n := by
    have h:=le_of_mul_le_mul_right (cost.trans enough) (Real.rpow_pos_of_pos npos _)
    change (minority p:ℝ)≤(q n:ℝ)
    linarith only [gap,h]
  have upper: easyCross (minority p) n ≤ easyCross (q n) n := siteLaw_real_mono_of_increasing cm
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 n (2*n)))
  have ub:(n:ℝ)≤(A+N+2)*r:=by
    have t:((N:ℝ)+2)≤((N:ℝ)+2)*r:=le_mul_of_one_le_right (by positivity) rp
    nlinarith only [ceil,t]
  refine ⟨8*n+7,by omega,?_,scale3_seed _ np (upper.trans low)⟩
  push_cast
  dsimp[K]
  nlinarith only [ub,rp]

theorem exterior_from_one_time_one_quad (q:ℕ→Icc (0:ℝ) 1){lam a:ℝ}
    (scale:Tendsto (fun n:ℕ=>((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)) atTop (𝓝 lam))
    (weak:Tendsto (fun n:ℕ=>easyCross (q n) n) atTop (𝓝 a))(rare:a<1/100) :
    OffCriticalCrossingDecay := by
  let Λ:=max 1 (lam+1)
  have Λp:0<Λ:=zero_lt_one.trans_le (le_max_left _ _)
  have gt:lam<Λ := (lt_add_one lam).trans_le (le_max_right _ _)
  exact outside_decay_from_one_measured_scale (near_seed_of_one_slice q Λp
    ((scale.eventually (eventually_lt_nhds gt)).mono (fun _ h=>h.le))
    ((weak.eventually (eventually_lt_nhds rare)).mono (fun _ h=>h.le)))

#print axioms scale3_seed
#print axioms near_seed_of_one_slice
#print axioms exterior_from_one_time_one_quad
end KiwiLean.R404.Triangular.Nolin
/-! An actual (integer) easy rhombus crossing supplies a compact
connected open crossing of ONE fixed charted quad in the literal
Voronoi encoding. The centers' piecewise-linear path stays inside
the actual sides, so no regularity of an open Euclidean cluster or
uniform boundary-continuity assumption is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

/-- Global inverse of the equilateral embedding in lattice units. -/
def axisEquiv : Plane ≃ₗ[ℝ] ℝ×ℝ where
  toFun z := (z 0-z 1/Real.sqrt 3, 2*z 1/Real.sqrt 3)
  invFun v := WithLp.toLp 2 ![v.1+v.2/2,Real.sqrt 3*v.2/2]
  left_inv z := by
    have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i
    fin_cases i <;> simp <;> field_simp [d]; ring
  right_inv v := by
    have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext <;> simp <;> field_simp [d]; ring
  map_add' x y := by
    apply Prod.ext <;> simp only [PiLp.add_apply,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c z := by
    apply Prod.ext <;> simp only [PiLp.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

def easyStation : Quad Plane := ⟨axisEquiv.toContinuousLinearEquiv.toHomeomorph,0,1,1,zero_lt_one,zero_lt_one⟩

private theorem easy_region_convex : Convex ℝ (rectangle easyStation) := by
  let Q : Set (ℝ×ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have E:rectangle easyStation=axisEquiv ⁻¹' Q:=by
    ext z
    change (0≤(axisEquiv z).1 ∧ (axisEquiv z).1≤1 ∧ |(axisEquiv z).2|≤1) ↔ _
    change _ ↔ (0≤(axisEquiv z).1 ∧ (axisEquiv z).1≤1) ∧ -1≤(axisEquiv z).2 ∧ (axisEquiv z).2≤1
    rw [abs_le]
    tauto
  rw [E]
  exact ((convex_Icc (0:ℝ) 1).prod (convex_Icc (-1:ℝ) 1)).linear_preimage axisEquiv.toLinearMap

theorem station_center (R:ℝ)(x:Site):axisEquiv (scaled R x)=((x.1:ℝ)/R,(x.2:ℝ)/R):=by
  have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  apply Prod.ext <;> simp [axisEquiv,scaled,equilateral,smul_eq_mul] <;> field_simp [d]; ring

private theorem station_inside {n:ℕ}(hn:0<n){x:Site}(h:x∈axisRectangle 0 (-(n:ℤ)) n (2*n)):
    scaled (n:ℝ) x ∈ rectangle easyStation:=by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have L: (0:ℤ)≤x.1:=h.1.1
  have R:x.1≤(n:ℤ):=by simpa only [zero_add] using h.1.2
  have B:-(n:ℤ)≤x.2:=h.2.1
  have T:x.2≤(n:ℤ):=by have :=h.2.2;push_cast at this;omega
  change 0≤(axisEquiv _).1 ∧ (axisEquiv _).1≤1 ∧ |(axisEquiv _).2|≤1
  rw [station_center]
  exact ⟨div_nonneg (by exact_mod_cast L) np.le,(div_le_one np).mpr (by exact_mod_cast R),
    abs_le.mpr ⟨(le_div_iff₀ np).mpr (by simpa only [neg_one_mul] using (show -(n:ℝ)≤(x.2:ℝ) by exact_mod_cast B)),
    (div_le_one np).mpr (by exact_mod_cast T)⟩⟩

theorem actual_rhombus_crosses_station {n:ℕ}(hn:0<n){ω:Config}
    (openR:ω∈horizontalRect 0 (-(n:ℤ)) n (2*n)) :
    crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation := by
  obtain ⟨a,b,ha,hb,P⟩:=openR
  let D:=openSites ω ∩ axisRectangle 0 (-(n:ℤ)) n (2*n)
  let V:=⋃ z∈openSites ω,tile (n:ℝ) z
  let H:=rectangle easyStation∩V
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have mem {x:Site}(hx:x∈D):scaled (n:ℝ) x ∈ H:=
    ⟨station_inside hn hx.2,mem_iUnion₂.mpr ⟨x,hx.1,center_mem_tile _ _⟩⟩
  have join {i j:Site}(w:Walk D i j):JoinedIn H (scaled (n:ℝ) i) (scaled (n:ℝ) j) := by
    obtain ⟨hi,steps⟩:=w
    induction steps with
    | refl => exact JoinedIn.refl (mem hi)
    | @tail j k pref step ih =>
      have hj: j∈D:=(show Walk D i j from ⟨hi,pref⟩).target_mem
      apply ih.trans
      apply JoinedIn.of_segment_subset
      intro z hz
      refine ⟨easy_region_convex.segment_subset (mem hj).1 (mem step.2).1 hz,?_⟩
      rw [segment_eq_image'] at hz
      obtain ⟨r,⟨r0,r1⟩,rfl⟩:=hz
      rcases segment_step_mem_tiles np step.1 r0 r1 with u|u
      · exact mem_iUnion₂.mpr ⟨j,hj.1,u⟩
      · exact mem_iUnion₂.mpr ⟨k,step.2.1,u⟩
  obtain ⟨f,hf⟩:=join P
  have wA: |(axisEquiv (scaled (n:ℝ) a)).2|≤1:=(mem P.1).1.2.2
  have wB: |(axisEquiv (scaled (n:ℝ) b)).2|≤1:=(mem P.target_mem).1.2.2
  refine ⟨range f,isCompact_range f.continuous,isPreconnected_range f.continuous,range_subset_iff.mpr hf,
    ⟨_,⟨0,f.source⟩,?_,wA⟩,_,⟨1,f.target⟩,?_,wB⟩
  · change (axisEquiv (scaled (n:ℝ) a)).1=0
    rw [station_center,ha];simp
  · change (axisEquiv (scaled (n:ℝ) b)).1=1
    rw [station_center,hb];simp [np.ne']

theorem easy_le_station (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n):
    Nolin.easyCross p n ≤ (siteLaw p).real {ω|crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation} :=
  (Nolin.horizontal_translate_le p 0 0 0 (-(n:ℤ)) n (2*n)).trans
    (measureReal_mono (fun _ h=>actual_rhombus_crosses_station hn h) (measure_ne_top _ _))

#print axioms easy_region_convex
#print axioms actual_rhombus_crosses_station
#print axioms easy_le_station
end KiwiLean.R404.Triangular.GPSPlane
/-! An upper closed-set Portmanteau argument suffices: the limiting
fixed crossing does NOT need a continuity-set assumption, and only
one time and one quad, not a phase diagram, is read. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def stationEvent : Set State := {k|easyStation∈k.crossed}
def stationR (n:ℕ) : {x:ℝ//0<x} := ⟨max (n:ℝ) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
def stationLaw (q:ℕ→GPSMarks.Bias)(n:ℕ) : ProbabilityMeasure State:=meshStateLaw (stationR n,q n)

theorem measured_easy_of_weak_station (q:ℕ→GPSMarks.Bias) {μ:ProbabilityMeasure State}
    (law:Tendsto (stationLaw q) atTop (𝓝 μ))
    (rare:(μ:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) :
    ∀ᶠ n:ℕ in atTop,Nolin.easyCross (q n) n≤1/100 := by
  have closed:IsClosed stationEvent:=fixed_crossing_closed easyStation
  have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
  filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt rare),eventually_ge_atTop (1:ℕ)] with n h hn
  have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
  have eq: ((stationLaw q n):Measure State) stationEvent =
      (siteLaw (q n)) {ω|crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation} := by
    change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) stationEvent = _
    rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
    apply congrArg (siteLaw (q n))
    ext w
    change crossed (⋃ z∈openSites w,tile (stationR n).val z) easyStation ↔ _
    rw [rp]
    rfl
  rw [eq] at h
  have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/100)] at real
  exact (easy_le_station (q n) hn).trans real

theorem exterior_from_one_weak_station (q:ℕ→GPSMarks.Bias) {A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {μ:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 μ))
    (rare:(μ:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (Nolin.near_seed_of_one_slice q Ap rate
    (measured_easy_of_weak_station q law rare))

#print axioms measured_easy_of_weak_station
#print axioms exterior_from_one_weak_station
end KiwiLean.R404.Triangular.GPSPlane
/-! Genuine physical signed clock and the native closed-set crossing
readout. The all-parameter exterior estimate requires one weak limiting
state at a single negative time whose probability of the one axial
station is < 1%; no uniformity across times and no marked/time-path
convergence is used in this implication. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem radius_clock_budget {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a)):
    ∀ᶠ n:ℕ in atTop,0<((n:ℝ)^2*f n)⁻¹ ∧ ((n:ℝ)^2*f n)⁻¹*(n:ℝ)^(3/4:ℝ)≤2/a := by
  filter_upwards [(sharp.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_nhds (half_lt_self ap)),
    eventually_gt_atTop (0:ℕ)] with n raw hp
  have np:0<(n:ℝ):=by exact_mod_cast hp
  change a/2 < f n*(n:ℝ)^(5/4:ℝ) at raw
  have p1:=Real.rpow_pos_of_pos np (5/4:ℝ)
  have fpos:0<f n:=pos_of_mul_pos_left ((half_pos ap).trans raw) p1.le
  have d:0<(n:ℝ)^2*f n:=mul_pos (sq_pos_of_pos np) fpos
  refine ⟨inv_pos.mpr d,?_⟩
  have both:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2 := by rw [←Real.rpow_add np];norm_num
  have inv:((n:ℝ)^2*f n)⁻¹*(n:ℝ)^(3/4:ℝ)=1/(f n*(n:ℝ)^(5/4:ℝ)):=by
    field_simp [d.ne',fpos.ne',p1.ne',np.ne'];nlinarith only [both]
  rw [inv];apply (div_le_div_iff₀ (mul_pos fpos p1) ap).mpr;linarith only [raw]

theorem exterior_from_one_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:(ν:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) : OffCriticalCrossingDecay := by
  let r (R:ℝ):=(R^2*f R)⁻¹
  let q (n:ℕ):=biasAt (max (r (stationR n).val) 0) (le_max_right _ _) t
  have near: (fun n:ℕ=>(stationR n).val)=ᶠ[atTop] (fun n:ℕ=>(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact max_eq_left (by exact_mod_cast hn)
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=tendsto_natCast_atTop_atTop.congr' near.symm
  have L:=radius_clock_budget ap sharp
  have hp:0<(-t)/a:=div_pos (neg_pos.mpr tn) ap
  apply exterior_from_one_weak_station q hp _ _ rare
  · filter_upwards [L,near] with n ⟨rp,budget⟩ align
    have db:(critical:ℝ)-(q n:ℝ) ≤ ((-t)/2)*r n := by
      change 1/2-rawBias (max (r (stationR n).val) 0) t ≤ _
      rw [align,max_eq_left (show 0≤r (n:ℝ) from rp.le),rawBias,ite_eq_left tn]
      linarith only [Real.add_one_le_exp (r n*t)]
    have n0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (3/4:ℝ)
    calc ((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ (((-t)/2)*r n)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right db n0
         _ = ((-t)/2)*(r n*(n:ℝ)^(3/4:ℝ)) := mul_assoc _ _ _
         _ ≤ ((-t)/2)*(2/a) := mul_le_mul_of_nonneg_left budget (by linarith)
         _ = _ := by ring
  · apply law.comp
    apply tendsto_approaching (fun n=>(stationR n).property) q Rinf _ (Eventually.of_forall (fun n=>rawBias_interior _ _ (le_max_right _ _)))
    apply tendsto_const_nhds.congr'
    filter_upwards [near,L] with n align ⟨rp,_⟩
    change t=signedLogTime (r (stationR n).val) (rawBias (max (r (stationR n).val) 0) t)
    rw [align,max_eq_left (show 0≤r n from rp.le),signedLogTime_rawBias rp]

#print axioms radius_clock_budget
#print axioms exterior_from_one_negative_state
end KiwiLean.R404.Triangular.GPSPlane
noncomputable section
namespace KiwiLean.R404.Triangular
open Set
def gpsFourArmClock (fourArm : ℝ → ℝ) (R : ℝ) : ℝ :=
  R^(-(2 : ℝ))/fourArm R
end KiwiLean.R404.Triangular
end
/-! The limiting-state existence is already forced by the dense
positive crossing input used for the main profile. The only extra
phase data below is the mass of one explicit closed test at one
negative time; no second trajectory, calibration or exterior
prelimit estimate is supplied. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem positive_clock_eq {R:ℝ}(rp:0<R) (f:ℝ→ℝ):
    gpsFourArmClock f R=(R^2*f R)⁻¹ := by
  rw [gpsFourArmClock,Real.rpow_neg rp.le,show R^(2:ℝ)=R^2 by norm_num,mul_inv_rev,div_eq_mul_inv]
  ring

theorem physical_approaching (f:ℝ→ℝ)(t:ℝ):
    approaching (gpsFourArmClock f) t=approaching (fun R:ℝ=>(R^2*f R)⁻¹) t := by
  unfold approaching
  have H:(fun x:Mesh=>signedLogTime (gpsFourArmClock f x.1.val) x.2.val)=
    (fun x:Mesh=>signedLogTime ((x.1.val^2*f x.1.val)⁻¹) x.2.val):=by
    funext x;rw [positive_clock_eq x.1.property]
  rw [H]

/-- At the given negative time the limiting law gives less than one
percent to this fixed true rhombus crossing. Its existence is not part
of this assumption: it will be independently constructed below. -/
def RareTime (rate:ℝ→ℝ):Prop := ∃t:ℝ,t<0 ∧ ∀ν:ProbabilityMeasure State,
  Tendsto meshStateLaw (approaching rate t) (𝓝 ν) →
  (ν:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)

theorem exterior_from_positive_quads_at_one_rare_time {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:RareTime (gpsFourArmClock f)) : OffCriticalCrossingDecay := by
  have pos:∀ᶠ R:ℝ in atTop,0<gpsFourArmClock f R := by
    filter_upwards [(GPSPoisson.sharp_rate ap sharp).1,eventually_gt_atTop (0:ℝ)] with R h rp
    rwa [positive_clock_eq rp]
  obtain ⟨law,hl⟩:=state_law_from_positive_crossings pos dense quad
  obtain ⟨t,tn,hRare⟩:=rare
  have weak:=hl t
  exact exterior_from_one_negative_state ap sharp tn (by rwa [←physical_approaching]) (hRare _ weak)

#print axioms physical_approaching
#print axioms exterior_from_positive_quads_at_one_rare_time
end KiwiLean.R404.Triangular.GPSPlane
/-! Genuine ordinary rectangular test quads. A compact connected
crossing of the 6-by-1 Cartesian strip entails one of nine fixed
aspect-two tests. This is a continuum argument: no assumption that
the connected witness is arcwise connected. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace
open scoped ENNReal Classical Topology

def coordinatePair : Plane ≃ₗ[ℝ] ℝ×ℝ where
  toFun z := (z 0,z 1)
  invFun v := WithLp.toLp 2 ![v.1,v.2]
  left_inv z := by ext i;fin_cases i <;> rfl
  right_inv v := by rcases v with ⟨x,y⟩;rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lowerOffset (d:ℝ):(ℝ×ℝ)≃ₜℝ×ℝ where
  toFun z:=(z.1,z.2-d)
  invFun z:=(z.1,z.2+d)
  left_inv z:=by ext <;> simp
  right_inv z:=by ext <;> simp
  continuous_toFun:=continuous_fst.prodMk (continuous_snd.sub continuous_const)
  continuous_invFun:=continuous_fst.prodMk (continuous_snd.add continuous_const)

def cartLong (vert:Bool)(z:Plane):ℝ:=if vert then z 1 else z 0
def cartWidth (vert:Bool)(z:Plane):ℝ:=if vert then z 0 else z 1
def cartesianBox (vert:Bool) (a b h:ℝ) (hp:0<h):Quad Plane :=
  let base:=coordinatePair.toContinuousLinearEquiv.toHomeomorph
  let chart:=if vert then base.trans (Homeomorph.prodComm ℝ ℝ) else base
  ⟨chart.trans (lowerOffset (b+h)),a,a+h,h,by linarith,hp⟩

private theorem cartesian_pair (v:Bool)(a b h:ℝ)(hp:0<h)(z:Plane):
    (cartesianBox v a b h hp).chart z=(cartLong v z,cartWidth v z-(b+h)):=by
  cases v <;> rfl
private theorem cartLong_cont (v:Bool):Continuous (cartLong v):=by
  cases v
  · exact coordinatePair.toContinuousLinearEquiv.continuous.fst
  · exact coordinatePair.toContinuousLinearEquiv.continuous.snd

/-- Clip at two exact heights, preserving a true compact connected
witness on the original plane. -/
theorem crop_cartesian {K:Set Plane} (hk:IsCompact K)(hc:IsPreconnected K)(v:Bool)
    {a b:ℝ}(ab:a<b)(low:∃x∈K,cartLong v x≤a)(high:∃x∈K,b≤cartLong v x):
    ∃ S:Set Plane, IsCompact S ∧ IsPreconnected S ∧ S⊆K ∧
      (∀x∈S, a≤cartLong v x ∧ cartLong v x≤b) ∧
      (∃x∈S,cartLong v x=a) ∧ ∃x∈S,cartLong v x=b:=by
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hk
  let :PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp hc
  obtain ⟨l,hl,lft⟩:=low
  obtain ⟨r,hr,rgt⟩:=high
  obtain ⟨H,kh,ch,band,⟨c,cin,ce⟩,d,din,de⟩:=GPSContinuum.strip_component
    ((cartLong_cont v).comp (continuous_subtype_val (p:=(·∈K)))) ab ⟨⟨l,hl⟩,lft⟩ ⟨⟨r,hr⟩,rgt⟩
  refine ⟨Subtype.val '' H,kh.image continuous_subtype_val,ch.isPreconnected.image _ continuous_subtype_val.continuousOn,
    fun _ ⟨x,_,e⟩=>e ▸ x.prop,?_,⟨c,mem_image_of_mem _ cin,ce⟩,d,mem_image_of_mem _ din,de⟩
  rintro _ ⟨x,xin,rfl⟩
  exact band xin

private theorem planar_cartesian_crossed {K V:Set Plane}(hk:IsCompact K)(hc:IsPreconnected K)
    (sub:K⊆V)(v:Bool)(a b h:ℝ)(hp:0<h)(low:∃x∈K,cartLong v x≤a)
    (high:∃x∈K,a+h≤cartLong v x)(wide:∀x∈K,b≤cartWidth v x ∧ cartWidth v x≤b+2*h):
    crossed V (cartesianBox v a b h hp):=by
  obtain ⟨S,sk,sc,ss,band,⟨l,il,el⟩,r,ir,er⟩:=crop_cartesian hk hc v (by linarith : a<a+h) low high
  have tight (z:Plane)(zS:z∈S):|cartWidth v z-(b+h)|≤h:= by
    obtain ⟨lo,hi⟩:=wide z (ss zS)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨S,sk,sc,?_,⟨l,il,?_⟩,r,ir,?_⟩
  · intro x hx
    refine ⟨?_,sub (ss hx)⟩
    change a≤((cartesianBox v a b h hp).chart x).1 ∧ _ ≤ a+h ∧ |((cartesianBox v a b h hp).chart x).2|≤h
    rw [cartesian_pair]
    exact ⟨(band x hx).1,(band x hx).2,tight x hx⟩
  · change ((cartesianBox v a b h hp).chart l).1=a ∧ |((cartesianBox v a b h hp).chart l).2|≤h
    rw [cartesian_pair];exact ⟨el,tight l il⟩
  · change ((cartesianBox v a b h hp).chart r).1=a+h ∧ |((cartesianBox v a b h hp).chart r).2|≤h
    rw [cartesian_pair];exact ⟨er,tight r ir⟩

def nineQuads (h:ℝ)(hp:0<h): Fin 5 ⊕ Fin 4 → Quad Plane :=
  Sum.elim (fun i=>cartesianBox true 0 ((i.val:ℝ)*h) h hp)
    (fun j=>cartesianBox false (((j.val:ℝ)+1)*h) 0 h hp)

theorem nine_cartesian_tests {V K:Set Plane} (hk:IsCompact K)(hc:IsPreconnected K)
    (sub:K⊆V){h:ℝ}(hp:0<h)(low:∃x∈K,x 1≤0)(high:∃x∈K,h≤x 1)
    (wide:∀x∈K,0≤x 0∧x 0≤6*h):
    ∃i:Fin 5 ⊕ Fin 4, crossed V (nineQuads h hp i):=by
  obtain ⟨S,sk,sc,ss,yband,⟨l,il,el⟩,r,ir,er⟩:=crop_cartesian hk hc true hp low high
  obtain ⟨m,im,least⟩:=sk.exists_isMinOn ⟨l,il⟩ (cartLong_cont false).continuousOn
  have mx:0≤m 0:=(wide m (ss im)).1
  let j:ℕ:=min ⌊m 0/h⌋₊ 4
  have j4:j≤4:=min_le_right _ _
  have jx:(j:ℝ)*h≤m 0:=by
    apply (le_div_iff₀ hp).mp
    exact (by exact_mod_cast min_le_left ⌊m 0/h⌋₊ 4 : (j:ℝ)≤(⌊m 0/h⌋₊:ℕ)).trans
      (Nat.floor_le (div_nonneg mx hp.le))
  by_cases fits:∀z∈S,z 0≤((j:ℝ)+2)*h
  · refine ⟨Sum.inl ⟨j,by omega⟩,planar_cartesian_crossed sk sc (ss.trans sub) true _ _ _ hp
       ⟨l,il,el.le⟩ ⟨r,ir,by simpa only [zero_add] using er.ge⟩ ?_⟩
    intro z hz
    change (j:ℝ)*h≤z 0 ∧ z 0≤(j:ℝ)*h+2*h
    have least':m 0≤z 0:=least hz
    exact ⟨jx.trans least',by linarith only [fits z hz]⟩
  · push Not at fits
    obtain ⟨z,hz,far⟩:=fits
    have jlt:j<4:=by
      by_contra! no
      have eq:j=4:=by omega
      rw [eq] at far
      norm_num only [Nat.cast_ofNat] at far
      linarith only [far,(wide z (ss hz)).2]
    have eq:j=⌊m 0/h⌋₊:=by unfold j at *;omega
    have narrow:m 0≤((j:ℝ)+1)*h:=by
      apply (div_le_iff₀ hp).mp
      rw [eq];exact (Nat.lt_floor_add_one _).le
    refine ⟨Sum.inr ⟨j,jlt⟩,planar_cartesian_crossed sk sc (ss.trans sub) false _ _ _ hp
      ⟨m,im,narrow⟩ ⟨z,hz,?_⟩ ?_⟩
    · change ((j:ℝ)+1)*h+h≤z 0
      linarith only [far]
    · intro x hx
      have b:=yband x hx
      change 0≤x 1 ∧ x 1≤h at b
      exact ⟨b.1,by change x 1≤0+2*h;linarith only [b.2,hp]⟩

#print axioms crop_cartesian
#print axioms nine_cartesian_tests
end KiwiLean.R404.Triangular.GPSPlane

/-! An actual half-width axial lattice connection forces one of nine
fixed ordinary Cartesian 1:2 quad tests in the true Voronoi encoding.
The lattice interchange of the two axes is exact for every Bernoulli
law; no rotation invariance of any continuum law is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def piece (n:ℕ):ℕ:=(n-1)/2
def screenSide:ℝ:=2/5
theorem screenSide_pos:0<screenSide:=by norm_num [screenSide]
def screens := nineQuads screenSide screenSide_pos
def screenHit (R:ℝ) (i:Fin 5 ⊕ Fin 4):Set Config:=
  {w|crossed (⋃ z∈openSites w,tile R z) (screens i)}

theorem exact_centres (R:ℝ)(x:Site):
    (scaled R x) 0=((x.1:ℝ)+(x.2:ℝ)/2)/R ∧
    (scaled R x) 1=(Real.sqrt 3*(x.2:ℝ)/2)/R:=by
  constructor <;> simp [scaled,equilateral,smul_eq_mul,div_eq_inv_mul]

theorem vertical_hits_nine {n:ℕ}(hn:100≤n){ω:Config}
    (ev:ω∈verticalRect 0 0 (2*n) (piece n)):
    ∃i:Fin 5⊕Fin 4, ω∈screenHit (n:ℝ) i := by
  obtain ⟨a,b,ha,hb,P⟩:=ev
  let k:=piece n
  let V:=⋃ z∈openSites ω,tile (n:ℝ) z
  let W:Set Plane:={z|0≤z 0 ∧ z 0≤6*screenSide}
  let D:=openSites ω ∩ axisRectangle 0 0 (2*n) k
  let H:=W ∩ V
  have n0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have k2:2*k≤n:=by dsimp only [k,piece];omega
  have k24:24*n≤50*k:=by dsimp only [k,piece];omega
  have k2':2*(k:ℝ)≤n:=by exact_mod_cast k2
  have k24':24*(n:ℝ)≤50*k:=by exact_mod_cast k24
  have ss:(5/3:ℝ)≤Real.sqrt 3:=by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  let X:Plane→ₗ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).comp coordinatePair.toLinearMap
  have cv:Convex ℝ W:=(convex_Icc (0:ℝ) (6*screenSide)).linear_preimage X
  have inside {x:Site}(h:x∈D):scaled (n:ℝ) x∈H:=by
    obtain ⟨hop,⟨u0,uk⟩,v0,vk⟩:=h
    have u:(x.1:ℝ)≤2*(n:ℝ):=by exact_mod_cast (by simpa only [zero_add,Nat.cast_mul,Nat.cast_ofNat] using uk : x.1≤2*(n:ℤ))
    have v:(x.2:ℝ)≤k:=by exact_mod_cast (by simpa only [zero_add] using vk : x.2≤(k:ℤ))
    have ux:0≤(x.1:ℝ):=by exact_mod_cast u0
    have vy:0≤(x.2:ℝ):=by exact_mod_cast v0
    refine ⟨?_,mem_iUnion₂.mpr ⟨x,hop,center_mem_tile _ _⟩⟩
    change 0≤(scaled (n:ℝ) x) 0 ∧ (scaled (n:ℝ) x) 0≤6*screenSide
    rw [(exact_centres _ _).1]
    constructor
    · exact div_nonneg (by linarith) n0.le
    · apply (div_le_iff₀ n0).mpr
      dsimp only [screenSide]
      linarith only [u,v,k2',n0]
  have join {i j:Site}(w:Walk D i j):JoinedIn H (scaled (n:ℝ) i) (scaled (n:ℝ) j):=by
    obtain ⟨hi,steps⟩:=w
    induction steps with
    | refl => exact JoinedIn.refl (inside hi)
    | @tail j z pref step ih =>
      have hj:j∈D:=(show Walk D i j from ⟨hi,pref⟩).target_mem
      apply ih.trans
      apply JoinedIn.of_segment_subset
      intro c hc
      refine ⟨cv.segment_subset (inside hj).1 (inside step.2).1 hc,?_⟩
      rw [segment_eq_image'] at hc
      obtain ⟨t,⟨t0,t1⟩,rfl⟩:=hc
      rcases segment_step_mem_tiles n0 step.1 t0 t1 with left|right
      · exact mem_iUnion₂.mpr ⟨j,hj.1,left⟩
      · exact mem_iUnion₂.mpr ⟨z,step.2.1,right⟩
  obtain ⟨path,mem⟩:=join P
  apply nine_cartesian_tests (K:=range path) (h:=screenSide) (isCompact_range path.continuous)
    (isPreconnected_range path.continuous) (fun _ ⟨t,e⟩=>e ▸ (mem t).2) screenSide_pos
  · refine ⟨scaled (n:ℝ) a,⟨0,path.source⟩,?_⟩
    rw [(exact_centres _ _).2,ha];simp
  · refine ⟨scaled (n:ℝ) b,⟨1,path.target⟩,?_⟩
    rw [(exact_centres _ _).2,hb,zero_add]
    change screenSide≤(Real.sqrt 3*(k:ℝ)/2)/(n:ℝ)
    apply (le_div_iff₀ n0).mpr
    have cost:=mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg k)
    dsimp only [screenSide]
    linarith only [cost,k24']
  · rintro _ ⟨t,rfl⟩
    exact (mem t).1

theorem concrete_horizontal_le_screens (p:Icc (0:ℝ) 1){n:ℕ}(hn:100≤n):
    (siteLaw p).real (horizontalRect 0 0 (piece n) (2*n)) ≤
      (siteLaw p).real (⋃ i:Fin 5⊕Fin 4,screenHit (n:ℝ) i):=by
  let H:=horizontalRect 0 0 (piece n) (2*n)
  have meas:MeasurableSet H:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have sub:orientConfig true false ⁻¹' H⊆verticalRect 0 0 (2*n) (piece n):=by
    rintro ω ⟨l,r,hl,hr,q⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      q.orient_of_mapsTo true false (fun _ h=>⟨h.1,⟨h.2.2,h.2.1⟩⟩)⟩
  have eq:=((measurePreserving_orientConfig true false p).measureReal_preimage meas.nullMeasurableSet).symm
  refine eq.le.trans (measureReal_mono (fun _ w=>?_) (measure_ne_top _ _))
  obtain ⟨i,hi⟩:=vertical_hits_nine hn (sub w)
  exact mem_iUnion.mpr ⟨i,hi⟩

#print axioms vertical_hits_nine
#print axioms concrete_horizontal_le_screens
end KiwiLean.R404.Triangular.GPSPlane



/-! An actual fixed finite family of ordinary Cartesian aspect-two
negative-phase tests at the one-percent threshold. Lattice slices have
a vacant separating column and are independent under the genuine
Bernoulli law, not under a postulated limit law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace ProbabilityTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

private theorem screen_reads (x y:ℤ)(w h:ℕ):
    EventReads (axisRectangle_finite x y w h).toFinset (horizontalRect x y w h):=by
  intro ω ν he
  apply propext
  apply local_horizontalRect
  intro z hz
  exact he ((axisRectangle_finite x y w h).mem_toFinset.mpr hz)

theorem true_seed_from_nine_bounds (p:Icc (0:ℝ) 1){n:ℕ}(hn:100≤n)
    (test:∀i:Fin 5⊕Fin 4,(siteLaw p).real (screenHit (n:ℝ) i) ≤ 1/90):
    Nolin.easyCross p n ≤ 1/100:=by
  let k:=piece n
  let d:ℤ:=(k:ℤ)+1
  let A:=horizontalRect 0 0 k (2*n)
  let B:=horizontalRect d 0 k (2*n)
  have kp:0<k:=by dsimp only [k,piece];omega
  have room:2*k+1≤n:=by dsimp only [k,piece];omega
  have nine:(siteLaw p).real (⋃i:Fin 5⊕Fin 4,screenHit (n:ℝ) i)≤1/10:=by
    calc _≤∑i:Fin 5⊕Fin 4,(siteLaw p).real (screenHit (n:ℝ) i):=measureReal_iUnion_fintype_le _
         _≤∑_i:Fin 5⊕Fin 4,(1/90:ℝ):=Finset.sum_le_sum (fun i _=>test i)
         _=_:=by norm_num
  have smallA:(siteLaw p).real A≤1/10:=(concrete_horizontal_le_screens p hn).trans nine
  have smallB:(siteLaw p).real B≤1/10:=
    (Nolin.horizontal_translate_le p d 0 0 0 k (2*n)).trans smallA
  have pick (x:ℤ)(lo:0≤x)(up:x+(k:ℤ)≤n):horizontalRect 0 0 n (2*n) ⊆ horizontalRect x 0 k (2*n):=by
    rintro ω ⟨l,r,hl,hr,q⟩
    obtain ⟨a,b,ha,hb,v⟩:=q.crosses_coordinate_slab (by omega : x<x+(k:ℤ)) (by omega : l.1≤x) (by omega : x+(k:ℤ)≤r.1)
    refine ⟨a,b,ha,hb,?_⟩
    apply v.mono
    intro z h
    exact ⟨h.1.1,h.2,h.1.2.2⟩
  have sub:horizontalRect 0 0 n (2*n)⊆A∩B:=fun _ h=>⟨pick 0 (by omega) (by omega) h,pick d (by dsimp[d];omega) (by dsimp[d];omega) h⟩
  have off:Disjoint (axisRectangle_finite 0 0 k (2*n)).toFinset (axisRectangle_finite d 0 k (2*n)).toFinset:=by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have a:z.1≤0+(k:ℤ):=((axisRectangle_finite 0 0 k (2*n)).mem_toFinset.mp ha).1.2
    have b:d≤z.1:=((axisRectangle_finite d 0 k (2*n)).mem_toFinset.mp hb).1.1
    dsimp[d] at b;omega
  apply (measureReal_mono (μ:=siteLaw p) sub (measure_ne_top _ _)).trans
  rw [siteLaw_multiply_of_disjoint_events p off (screen_reads _ _ _ _) (screen_reads _ _ _ _)]
  exact (mul_le_mul smallA smallB measureReal_nonneg (by norm_num)).trans (by norm_num)

def cartesianStationRare (ν:ProbabilityMeasure State):Prop:=
  ∀i:Fin 5⊕Fin 4,(ν:Measure State) {k|screens i∈k.crossed}≤ENNReal.ofReal (1/100:ℝ)

theorem near_seed_from_cartesian_weak (q:ℕ→GPSMarks.Bias){A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {ν:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 ν))
    (rare:cartesianStationRare ν):Nolin.NearEasySeed:=by
  have individual (i:Fin 5⊕Fin 4):∀ᶠ n:ℕ in atTop,(siteLaw (q n)).real (screenHit (n:ℝ) i)≤1/90:=by
    let E:Set State:={k|screens i∈k.crossed}
    have closed:IsClosed E:=fixed_crossing_closed _
    have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
    have slack:ENNReal.ofReal (1/100:ℝ)<ENNReal.ofReal (1/90:ℝ):=(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt ((rare i).trans_lt slack)),eventually_ge_atTop (1:ℕ)] with n h hn
    have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
    have eq: ((stationLaw q n):Measure State) E=(siteLaw (q n)) (screenHit (n:ℝ) i):=by
      change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) E=_
      rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
      apply congrArg (siteLaw (q n))
      ext w
      change crossed (⋃ z∈openSites w,tile (stationR n).val z) (screens i) ↔ _
      rw [rp]
      rfl
    rw [eq] at h
    have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/90)] at real
  apply Nolin.near_seed_of_one_slice q Ap rate
  filter_upwards [Filter.eventually_all.mpr individual,eventually_ge_atTop (100:ℕ)] with n small big
  exact true_seed_from_nine_bounds (q n) big small

#print axioms true_seed_from_nine_bounds
#print axioms near_seed_from_cartesian_weak
end KiwiLean.R404.Triangular.GPSPlane


/-! Genuine physical signed clock, with a threshold on nine literal
Cartesian aspect-two quads rather than an axial or all-scale input.
Translations and the two orientations are explicit; no rotational
invariance or color duality of a postulated limit has been asserted. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem exterior_from_cartesian_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:cartesianStationRare ν) : OffCriticalCrossingDecay := by
  let r (R:ℝ):=(R^2*f R)⁻¹
  let q (n:ℕ):=biasAt (max (r (stationR n).val) 0) (le_max_right _ _) t
  have near: (fun n:ℕ=>(stationR n).val)=ᶠ[atTop] (fun n:ℕ=>(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact max_eq_left (by exact_mod_cast hn)
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=tendsto_natCast_atTop_atTop.congr' near.symm
  have L:=radius_clock_budget ap sharp
  have hp:0<(-t)/a:=div_pos (neg_pos.mpr tn) ap
  apply Nolin.outside_decay_from_one_measured_scale
  apply near_seed_from_cartesian_weak q hp _ _ rare
  · filter_upwards [L,near] with n ⟨rp,budget⟩ align
    have db:(critical:ℝ)-(q n:ℝ) ≤ ((-t)/2)*r n := by
      change 1/2-rawBias (max (r (stationR n).val) 0) t ≤ _
      rw [align,max_eq_left (show 0≤r (n:ℝ) from rp.le),rawBias,ite_eq_left tn]
      linarith only [Real.add_one_le_exp (r n*t)]
    have n0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (3/4:ℝ)
    calc ((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ (((-t)/2)*r n)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right db n0
         _ = ((-t)/2)*(r n*(n:ℝ)^(3/4:ℝ)) := mul_assoc _ _ _
         _ ≤ ((-t)/2)*(2/a) := mul_le_mul_of_nonneg_left budget (by linarith)
         _ = _ := by ring
  · apply law.comp
    apply tendsto_approaching (fun n=>(stationR n).property) q Rinf _ (Eventually.of_forall (fun n=>rawBias_interior _ _ (le_max_right _ _)))
    apply tendsto_const_nhds.congr'
    filter_upwards [near,L] with n align ⟨rp,_⟩
    change t=signedLogTime (r (stationR n).val) (rawBias (max (r (stationR n).val) 0) t)
    rw [align,max_eq_left (show 0≤r n from rp.le),signedLogTime_rawBias rp]

def CartesianRareTime (rate:ℝ→ℝ):Prop := ∃t:ℝ,t<0 ∧ ∀ν:ProbabilityMeasure State,
  Tendsto meshStateLaw (approaching rate t) (𝓝 ν) →
  cartesianStationRare ν

theorem exterior_from_nine_ordinary_corners {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:CartesianRareTime (gpsFourArmClock f)) : OffCriticalCrossingDecay := by
  have pos:∀ᶠ R:ℝ in atTop,0<gpsFourArmClock f R := by
    filter_upwards [(GPSPoisson.sharp_rate ap sharp).1,eventually_gt_atTop (0:ℝ)] with R h rp
    rwa [positive_clock_eq rp]
  obtain ⟨law,hl⟩:=state_law_from_positive_crossings pos dense quad
  obtain ⟨t,tn,hRare⟩:=rare
  have weak:=hl t
  exact exterior_from_cartesian_negative_state ap sharp tn (by rwa [←physical_approaching]) (hRare _ weak)

#print axioms exterior_from_cartesian_negative_state
#print axioms exterior_from_nine_ordinary_corners
end KiwiLean.R404.Triangular.GPSPlane
/-! Every subsequential weak law of the genuine homogeneous triangular
Voronoi state is invariant under every continuum translation.  No
conformal invariance, time-path limit, or regularity of an individual
quad indicator is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace GPSQuad
open scoped ENNReal Classical Topology

def translateAmbient (u:Plane):Plane≃ₜPlane where
  toFun x:=u+x
  invFun x:=x-u
  left_inv x:=by dsimp;abel
  right_inv x:=by dsimp;abel
  continuous_toFun:=continuous_const.add continuous_id
  continuous_invFun:=continuous_id.sub continuous_const

theorem translate_ambient_cont:Continuous (fun z:Plane×Plane=>translateAmbient z.1 z.2):=
  continuous_fst.add continuous_snd
theorem translate_inverse_cont:Continuous (fun z:Plane×Plane=>(translateAmbient z.1).symm z.2):=
  continuous_snd.sub continuous_fst

def translateState (u:Plane):State→State:=
  GPSHereditary.push (quadAction (translateAmbient u)) (robust_pull (translateAmbient u))
theorem continuous_translateState:Continuous (fun z:Plane×State=>translateState z.1 z.2):=
  GPSHereditary.continuous_push (fun u=>quadAction (translateAmbient u))
    (continuous_pull (fun u=>(translateAmbient u).symm) translate_inverse_cont translate_ambient_cont)
    (continuous_pull translateAmbient translate_ambient_cont translate_inverse_cont) (fun u=>robust_pull (translateAmbient u))
theorem measurable_translateState (u:Plane):Measurable (translateState u):=
  (continuous_translateState.comp ((continuous_const (y:=u)).prodMk continuous_id)).measurable

theorem translate_tile (R:ℝ)(i j:Site):
    translateAmbient (scaled R i) '' tile R j = tile R (i+j):=by
  ext u
  obtain ⟨v,rfl⟩:=(translateAmbient (scaled R i)).surjective u
  rw [(translateAmbient (scaled R i)).injective.mem_set_image]
  have d(k:Site):dist (translateAmbient (scaled R i) v) (scaled R (i+k))=dist v (scaled R k):=by
    change dist (scaled R i+v) _=_
    have c:scaled R (i+k)=scaled R i+scaled R k:=by simp only [scaled,equilateral_add,smul_add]
    rw [c]
    change dist (scaled R i+v) (scaled R i+scaled R k)=_
    simp only [dist_eq_norm,add_sub_add_left_eq_sub]
  constructor
  · intro h k
    obtain ⟨k,rfl⟩:=(Equiv.addLeft i).surjective k
    change dist (translateAmbient (scaled R i) v) (scaled R (i+j)) ≤ dist (translateAmbient (scaled R i) v) (scaled R (i+k))
    rw [d,d];exact h k
  · intro h k
    have H:=h (i+k)
    change dist (translateAmbient (scaled R i) v) (scaled R (i+j)) ≤ dist (translateAmbient (scaled R i) v) (scaled R (i+k)) at H
    simpa only [d] using H

theorem translate_encode (R:ℝ)(rp:0<R)(i:Site)(w:Config):
    translateState (scaled R i) (encode R rp w) = encode R rp (shiftConfig (-i) w):=by
  apply GPSHereditary.State.ext_crossed
  ext q
  change crossed (⋃z∈openSites w,tile R z) (pullQuad (translateAmbient (scaled R i)) q) ↔ _
  rw [←crossed_image]
  have eq:translateAmbient (scaled R i) '' (⋃z∈openSites w,tile R z) = ⋃z∈openSites (shiftConfig (-i) w),tile R z:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨j,op,yes⟩:=mem_iUnion₂.mp hy
      refine mem_iUnion₂.mpr ⟨i+j,?_,?_⟩
      · change w (-i+(i+j))=true
        rw [show -i+(i+j)=j by abel];exact op
      · rw [←translate_tile R i j];exact mem_image_of_mem _ yes
    · intro hx
      obtain ⟨j,op,yes⟩:=mem_iUnion₂.mp hx
      have cut:i+(-i+j)=j:=by abel
      have H:x∈translateAmbient (scaled R i) '' tile R (-i+j):=by
        rw [translate_tile,cut];exact yes
      obtain ⟨y,hy,rfl⟩:=H
      exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨-i+j,op,hy⟩)
  rw [eq];rfl

theorem true_lattice_translation {R:ℝ}(rp:0<R)(p:GPSMarks.Bias)(i:Site):
    MeasurePreserving (translateState (scaled R i)) (meshStateLaw (⟨R,rp⟩,p):Measure State)
      (meshStateLaw (⟨R,rp⟩,p):Measure State):=by
  refine ⟨measurable_translateState _,?_⟩
  let g:=shiftConfig (-i)
  have pres:=measurePreserving_shiftConfig p (-i)
  change ((siteLaw p).map (encode R rp)).map _=(siteLaw p).map (encode R rp)
  rw [Measure.map_map (measurable_translateState _) (continuous_encode R rp).measurable,
    show translateState (scaled R i) ∘ encode R rp=encode R rp ∘ g from funext (translate_encode R rp i),
    ←Measure.map_map (continuous_encode R rp).measurable pres.measurable,pres.map_eq]

private theorem invariant_varying_action {P X:Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space (ProbabilityMeasure X)]
    {u:ℕ→P}{v:P}{a:ℕ→ProbabilityMeasure X}{μ:ProbabilityMeasure X}{f:P→X→X}
    (ct:Continuous (fun z:P×X=>f z.1 z.2))(sc:Tendsto u atTop (𝓝 v))(weak:Tendsto a atTop (𝓝 μ))
    (same:∀n,MeasurePreserving (f (u n)) (a n:Measure X) (a n:Measure X))(me:Measurable (f v)):
    MeasurePreserving (f v) (μ:Measure X) (μ:Measure X):=by
  have move:Tendsto a atTop (𝓝 (μ.map (f v))):=by
    apply tendsto_probabilityMeasure_of_varying_map weak _ _ same ⟨me,rfl⟩ ∅ measure_empty
    intro k x y kin xin _
    exact (ct.tendsto (v,y)).comp ((sc.comp kin).prodMk_nhds xin)
  have eql:=tendsto_nhds_unique move weak
  exact ⟨me,congrArg (fun z:ProbabilityMeasure X=>(z:Measure X)) eql⟩

theorem weak_translation_invariance {R:ℕ→ℝ}(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (p:ℕ→GPSMarks.Bias){ν:ProbabilityMeasure State}
    (conv:Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 ν))(u:Plane):
    MeasurePreserving (translateState u) (ν:Measure State) (ν:Measure State):=by
  choose i near using fun n=>exists_equilateral_center_near u (rp n)
  have cent:Tendsto (fun n=>scaled (R n) (i n)) atTop (𝓝 u):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (g:=fun n=>(2/3:ℝ)*(R n)⁻¹) (Eventually.of_forall fun _=>dist_nonneg)
      (Eventually.of_forall fun n=>by simpa only [dist_comm u] using near n)
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp inf).const_mul (2/3:ℝ)
  exact invariant_varying_action continuous_translateState cent conv
    (fun n=>true_lattice_translation (rp n) (p n) (i n)) (measurable_translateState u)

#print axioms translate_encode
#print axioms true_lattice_translation
#print axioms weak_translation_invariance
end KiwiLean.R404.Triangular.GPSPlane


/-! Reduction from nine exact Cartesian tests to the horizontal and
vertical tests at the origin.  Different chart parametrizations are
identified only for the true encoded Voronoi configurations.  The
stationarity of the *weak limit* is proved, not assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace ProbabilityTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def horizontalVector (d:ℝ):Plane:=WithLp.toLp 2 ![d,0]
def originBox (v:Bool):Quad Plane:=cartesianBox v 0 0 screenSide screenSide_pos
def slideBox (v:Bool)(d:ℝ):Quad Plane:=pullQuad (translateAmbient (horizontalVector (-d))) (originBox v)
def rawBox (v:Bool)(d:ℝ):Quad Plane:=if v then cartesianBox true 0 d screenSide screenSide_pos
  else cartesianBox false d 0 screenSide screenSide_pos

theorem same_slide_rectangle (v:Bool)(d:ℝ):rectangle (slideBox v d)=rectangle (rawBox v d):=by
  cases v <;> ext z
  · change (0≤-d+z 0 ∧ -d+z 0≤0+screenSide ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔
      d≤z 0 ∧ z 0≤d+screenSide ∧ |z 1-(0+screenSide)|≤screenSide
    simp only [zero_add]
    constructor <;> rintro ⟨lo,hi,w⟩ <;> exact ⟨by linarith,by linarith,w⟩
  · change (0≤0+z 1 ∧ 0+z 1≤0+screenSide ∧ |(-d+z 0)-(0+screenSide)|≤screenSide) ↔
      0≤z 1 ∧ z 1≤0+screenSide ∧ |z 0-(d+screenSide)|≤screenSide
    simp only [zero_add]
    rw [show -d+z 0-screenSide=z 0-(d+screenSide) by ring]

theorem same_slide_side (v:Bool)(d:ℝ)(b:Bool):side (slideBox v d) b=side (rawBox v d) b:=by
  cases v <;> ext z
  · change ((-d+z 0)=(if b then 0+screenSide else 0) ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔
      (z 0=(if b then d+screenSide else d) ∧ |z 1-(0+screenSide)|≤screenSide)
    cases b
    · change ((-d+z 0)=0 ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔ z 0=d ∧ |z 1-(0+screenSide)|≤screenSide
      simp only [zero_add];constructor <;> rintro ⟨a,w⟩ <;> exact ⟨by linarith,w⟩
    · change ((-d+z 0)=0+screenSide ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔ z 0=d+screenSide ∧ |z 1-(0+screenSide)|≤screenSide
      simp only [zero_add];constructor <;> rintro ⟨a,w⟩ <;> exact ⟨by linarith,w⟩
  · change ((0+z 1)=(if b then 0+screenSide else 0) ∧ |(-d+z 0)-(0+screenSide)|≤screenSide) ↔
      (z 1=(if b then 0+screenSide else 0) ∧ |z 0-(d+screenSide)|≤screenSide)
    simp only [zero_add]
    rw [show -d+z 0-screenSide=z 0-(d+screenSide) by ring]

def screenV : Fin 5⊕Fin 4→Bool:=Sum.elim (fun _=>true) (fun _=>false)
def screenD : Fin 5⊕Fin 4→ℝ:=Sum.elim (fun i=>(i.val:ℝ)*screenSide) (fun j=>((j.val:ℝ)+1)*screenSide)

theorem true_slide_screen (V:Set Plane)(i:Fin 5⊕Fin 4):
    crossed V (slideBox (screenV i) (screenD i)) ↔ crossed V (screens i):=by
  have E:rawBox (screenV i) (screenD i)=screens i:=by cases i <;> rfl
  rw [←E]
  simp only [crossed,same_slide_rectangle,same_slide_side]

def originPhaseRare (ν:ProbabilityMeasure State):Prop:=
  ∀v:Bool,(ν:Measure State) {s|originBox v∈s.crossed}≤ENNReal.ofReal (1/100:ℝ)

theorem station_moved_bounds {q:ℕ→GPSMarks.Bias}{ν:ProbabilityMeasure State}
    (law:Tendsto (stationLaw q) atTop (𝓝 ν))(rare:originPhaseRare ν)(i:Fin 5⊕Fin 4):
    (ν:Measure State) {s|slideBox (screenV i) (screenD i) ∈ s.crossed} ≤ ENNReal.ofReal (1/100:ℝ):=by
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=by
    apply tendsto_natCast_atTop_atTop.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (max_eq_left (by exact_mod_cast hn) : max (n:ℝ) 1=n).symm
  let u:=horizontalVector (-(screenD i))
  have sym:=weak_translation_invariance (fun n=>(stationR n).property) Rinf q law u
  let E:Set State:={s|originBox (screenV i)∈s.crossed}
  have me:MeasurableSet E:=(fixed_crossing_closed _).measurableSet
  calc _=(ν:Measure State) (translateState u ⁻¹' E):=rfl
       _=(ν:Measure State) E:=sym.measure_preimage me.nullMeasurableSet
       _≤_:=rare (screenV i)
theorem near_seed_from_two_cartesian (q:ℕ→GPSMarks.Bias){A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {ν:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 ν))
    (rare:originPhaseRare ν):Nolin.NearEasySeed:=by
  have individual (i:Fin 5⊕Fin 4):∀ᶠ n:ℕ in atTop,(siteLaw (q n)).real (screenHit (n:ℝ) i)≤1/90:=by
    let E:Set State:={k|slideBox (screenV i) (screenD i)∈k.crossed}
    have closed:IsClosed E:=fixed_crossing_closed _
    have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
    have slack:ENNReal.ofReal (1/100:ℝ)<ENNReal.ofReal (1/90:ℝ):=(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt ((station_moved_bounds law rare i).trans_lt slack)),eventually_ge_atTop (1:ℕ)] with n h hn
    have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
    have eq: ((stationLaw q n):Measure State) E=(siteLaw (q n)) (screenHit (n:ℝ) i):=by
      change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) E=_
      rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
      apply congrArg (siteLaw (q n))
      ext w
      change crossed (⋃ z∈openSites w,tile (stationR n).val z) (slideBox (screenV i) (screenD i)) ↔ _
      rw [rp]
      exact true_slide_screen _ i
    rw [eq] at h
    have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/90)] at real
  apply Nolin.near_seed_of_one_slice q Ap rate
  filter_upwards [Filter.eventually_all.mpr individual,eventually_ge_atTop (100:ℕ)] with n small big
  exact true_seed_from_nine_bounds (q n) big small

#print axioms true_slide_screen
#print axioms station_moved_bounds
#print axioms near_seed_from_two_cartesian
end KiwiLean.R404.Triangular.GPSPlane


/-! Genuine physical signed clock, with a threshold on two ordinary 1:2 Cartesian rectangles at the origin; stationarity and all translated test costs are derived from the genuine iid triangular mesh. No continuum rotation law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem seed_from_two_cartesian_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:originPhaseRare ν) : Nolin.NearEasySeed := by
  let r (R:ℝ):=(R^2*f R)⁻¹
  let q (n:ℕ):=biasAt (max (r (stationR n).val) 0) (le_max_right _ _) t
  have near: (fun n:ℕ=>(stationR n).val)=ᶠ[atTop] (fun n:ℕ=>(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact max_eq_left (by exact_mod_cast hn)
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=tendsto_natCast_atTop_atTop.congr' near.symm
  have L:=radius_clock_budget ap sharp
  have hp:0<(-t)/a:=div_pos (neg_pos.mpr tn) ap
  apply near_seed_from_two_cartesian q hp _ _ rare
  · filter_upwards [L,near] with n ⟨rp,budget⟩ align
    have db:(critical:ℝ)-(q n:ℝ) ≤ ((-t)/2)*r n := by
      change 1/2-rawBias (max (r (stationR n).val) 0) t ≤ _
      rw [align,max_eq_left (show 0≤r (n:ℝ) from rp.le),rawBias,ite_eq_left tn]
      linarith only [Real.add_one_le_exp (r n*t)]
    have n0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (3/4:ℝ)
    calc ((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ (((-t)/2)*r n)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right db n0
         _ = ((-t)/2)*(r n*(n:ℝ)^(3/4:ℝ)) := mul_assoc _ _ _
         _ ≤ ((-t)/2)*(2/a) := mul_le_mul_of_nonneg_left budget (by linarith)
         _ = _ := by ring
  · apply law.comp
    apply tendsto_approaching (fun n=>(stationR n).property) q Rinf _ (Eventually.of_forall (fun n=>rawBias_interior _ _ (le_max_right _ _)))
    apply tendsto_const_nhds.congr'
    filter_upwards [near,L] with n align ⟨rp,_⟩
    change t=signedLogTime (r (stationR n).val) (rawBias (max (r (stationR n).val) 0) t)
    rw [align,max_eq_left (show 0≤r n from rp.le),signedLogTime_rawBias rp]

theorem exterior_from_two_cartesian_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:originPhaseRare ν) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (seed_from_two_cartesian_negative_state ap sharp tn law rare)

def OriginRareTime (rate:ℝ→ℝ):Prop := ∃t:ℝ,t<0 ∧ ∀ν:ProbabilityMeasure State,
  Tendsto meshStateLaw (approaching rate t) (𝓝 ν) →
  originPhaseRare ν

theorem seed_from_two_ordinary_rectangles {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:OriginRareTime (gpsFourArmClock f)) : Nolin.NearEasySeed := by
  have pos:∀ᶠ R:ℝ in atTop,0<gpsFourArmClock f R := by
    filter_upwards [(GPSPoisson.sharp_rate ap sharp).1,eventually_gt_atTop (0:ℝ)] with R h rp
    rwa [positive_clock_eq rp]
  obtain ⟨law,hl⟩:=state_law_from_positive_crossings pos dense quad
  obtain ⟨t,tn,hRare⟩:=rare
  have weak:=hl t
  exact seed_from_two_cartesian_negative_state ap sharp tn (by rwa [←physical_approaching]) (hRare _ weak)

theorem exterior_from_two_ordinary_rectangles {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:OriginRareTime (gpsFourArmClock f)) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (seed_from_two_ordinary_rectangles ap sharp dense quad rare)

#print axioms seed_from_two_ordinary_rectangles
#print axioms exterior_from_two_cartesian_negative_state
#print axioms exterior_from_two_ordinary_rectangles
end KiwiLean.R404.Triangular.GPSPlane


/-! An actual one-time Bernoulli seed bounds the first failed square at
*every* fixed threshold, uniformly over all noncritical parameters. No
Kesten product or upper length hypothesis is built into this implication. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem square_le_easy (p:Icc (0:ℝ) 1)(s:ℕ):
    (siteLaw p).real (horizontalRect 0 0 s s)≤easyCross p s:=by
  apply measureReal_mono (μ:=siteLaw p) _ (measure_ne_top _ _)
  rintro ω ⟨a,b,left,right,w⟩
  refine ⟨a,b,left,right,?_⟩
  apply w.mono
  rintro z ⟨op,x,y⟩
  refine ⟨op,x,y.1,?_⟩
  have up:=y.2
  change z.2≤0+(2*s:ℕ)
  change z.2≤0+(s:ℤ) at up
  push_cast;omega

theorem upper_first_square_from_actual_seed (near:NearEasySeed){ε:ℝ}(ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀p:Icc (0:ℝ) 1,p≠critical→
     (∃n:ℕ,below ε p n) ∧ (crossingLength ε p:ℝ)≤C*referenceRadius p:=by
  obtain ⟨K,Kp,H⟩:=easy_seed_all_probabilities near
  have drop:Tendsto (fun n:ℕ=>exp (-(n:ℝ))) atTop (𝓝 0):=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,cut⟩:∃m:ℕ,exp (-(m:ℝ))<ε:=(drop.eventually (eventually_lt_nhds ep)).exists
  let c:ℝ:=2*((m:ℝ)+1)
  have cp:0<c:=by dsimp only [c];positivity
  refine ⟨c*K,mul_pos cp Kp,?_⟩
  intro p pc
  obtain ⟨n,np,sz,seed⟩:=H p (fun e=>pc (Subtype.ext e))
  let s:ℕ:=2*(m+1)*(n+1)
  have sp:0<s:=by dsimp only [s];positivity
  have scale:(s:ℝ)=c*((n:ℝ)+1):=by simp only [s,c,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have threshold:below ε p s:=by
    refine ⟨sp,(square_le_easy (minority p) s).trans ((easy_all_sizes _ np seed s).trans ?_)⟩
    rw [←Real.exp_add]
    apply (show exp (1 + -(s:ℝ)/(2*((n:ℝ)+1)))=exp (-(m:ℝ)) from ?_).le.trans cut.le
    congr 1
    rw [scale]
    dsimp only [c]
    field_simp [show (n:ℝ)+1≠0 by positivity] ; ring
  have length:crossingLength ε p≤s:=by
    rw [crossingLength,dite_eq_left (show ∃n,below ε p n from ⟨s,threshold⟩)]
    exact Nat.find_min' _ threshold
  refine ⟨⟨s,threshold⟩,?_⟩
  calc (crossingLength ε p:ℝ)≤(s:ℝ):=by exact_mod_cast length
       _=c*((n:ℝ)+1):=scale
       _≤c*(K*referenceRadius p):=mul_le_mul_of_nonneg_left sz cp.le
       _=(c*K)*referenceRadius p:=(mul_assoc _ _ _).symm

#print axioms upper_first_square_from_actual_seed
end KiwiLean.R404.Triangular.Nolin