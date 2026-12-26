import KiwiLean.R405.ChartedOmission
import KiwiLean.R405.CompactOpenRecurrenceLimits
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # An actual recurrent holomorphic automorphism on the whole marked component
A consolidated native certificate; the component headings locate the ingredients. -/

/-! # Local ambient normality on a whole noncompact Fatou component
Local spherical normality is not by definition existence of a single
subsequence over the entire component. Variable-point evaluation first forces
equicontinuity, and compact-open Ascoli then extracts one limit on every window
simultaneously. No global domain compactness or preselected subsequence. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology Metric

theorem normal_neighborhood_equicontinuousAt {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
    (F:I→C(X,Y)) {x:X} {U:Set X} (hu:U∈𝓝 x)
    (norm:∀ seq:ℕ→I, ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∃ g:X→Y,TendstoLocallyUniformlyOn (fun n => (F (seq (φ n)):X→Y)) g atTop U) :
    EquicontinuousAt (fun i => (F i:X→Y)) x := by
  rw [Metric.equicontinuousAt_iff]
  by_contra h
  push Not at h
  obtain ⟨e,he,bad⟩ := h
  have choices (n:ℕ) : ∃ y:X,dist y x<1/((n:ℝ)+1) ∧ ∃ i:I,e≤dist (F i x) (F i y) := by
    exact bad (1/((n:ℝ)+1)) (by positivity)
  choose y hy i hb using choices
  have yy : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro d hd
    exact ((tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 d hd).mono
      fun n hn => (hy n).trans hn
  obtain ⟨φ,hφ,g,hg⟩ := norm i
  have hx : x∈U := mem_of_mem_nhds hu
  have gc := hg.continuousOn (Frequently.of_forall fun n => (F (i (φ n))).continuous.continuousOn)
  have ys : Tendsto (y ∘ φ) atTop (𝓝[U] x) := by
    rw [nhdsWithin_eq_nhds.mpr hu];exact yy.comp hφ.tendsto_atTop
  have both := (hg.tendsto_at hx).dist (hg.tendsto_comp (gc x hx) hx ys)
  have H := ge_of_tendsto both (Eventually.of_forall fun n => hb (φ n))
  rw [dist_self] at H
  exact (not_le_of_gt he) H

theorem locally_normal_equicontinuous {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
    (F:I→C(X,Y)) (loc:∀ x:X,∃ U∈𝓝 x,∀ seq:ℕ→I, ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∃ g:X→Y,TendstoLocallyUniformlyOn (fun n => (F (seq (φ n)):X→Y)) g atTop U) :
    Equicontinuous (fun i => (F i:X→Y)) := by
  intro x
  obtain ⟨U,hu,hN⟩ := loc x
  exact normal_neighborhood_equicontinuousAt F hu hN

theorem compact_open_limit_of_equicontinuity {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
    [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace Y] [SecondCountableTopology Y]
    (F:I→C(X,Y)) (H:Equicontinuous (fun i => (F i:X→Y)))
    (seq:ℕ→I) : ∃ (φ:ℕ→ℕ),StrictMono φ ∧ ∃ g:C(X,Y),Tendsto (fun n => F (seq (φ n))) atTop (𝓝 g) := by
  let S := range F
  have sub : Equicontinuous (fun (q:S) => (q.1:X→Y)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro e he
    obtain ⟨d,hd,ctl⟩ := Metric.equicontinuousAt_iff.mp (H x) e he
    refine ⟨d,hd,?_⟩
    rintro z hz ⟨_,i,rfl⟩
    exact ctl z hz i
  let : T2Space (UniformOnFun X Y {K:Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (sUnion_eq_univ_iff.mpr fun x =>
      ⟨{x},isCompact_singleton,mem_singleton x⟩)
  have emb := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α:=X) (β:=Y)).isClosedEmbedding
  have comp : IsCompact (closure S) := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F:=fun f:C(X,Y) => (f:X→Y)) (𝔖:={K:Set X | IsCompact K}) (fun _ h => h) emb
    (fun K _ => sub.equicontinuousOn K) (fun _ _ _ _ => ⟨univ,isCompact_univ,fun _ _ => mem_univ _⟩)
  obtain ⟨g,_,φ,hφ,hg⟩ := comp.tendsto_subseq (x:=fun n => F (seq n)) (fun n => subset_closure (mem_range_self _))
  exact ⟨φ,hφ,g,hg⟩

theorem compact_open_limit_of_local_normality {X Y I:Type*} [MetricSpace X] [MetricSpace Y]
    [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace Y] [SecondCountableTopology Y]
    (F:I→C(X,Y)) (loc:∀ x:X,∃ U∈𝓝 x,∀ seq:ℕ→I, ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∃ g:X→Y,TendstoLocallyUniformlyOn (fun n => (F (seq (φ n)):X→Y)) g atTop U)
    (seq:ℕ→I) : ∃ (φ:ℕ→ℕ),StrictMono φ ∧ ∃ g:C(X,Y),Tendsto (fun n => F (seq (φ n))) atTop (𝓝 g) :=
  compact_open_limit_of_equicontinuity F (locally_normal_equicontinuous F loc) seq

#print axioms normal_neighborhood_equicontinuousAt
#print axioms locally_normal_equicontinuous
#print axioms compact_open_limit_of_local_normality
end KiwiLean.R405.DynamicsCertificate



/-! # Compact survival and intrinsic analytic identity for Fatou limits
The original compact oval stays onto under compact-open limits. Combined with
the identity principle in genuine local coordinates this detects the identity
of an *analytic* adjacent-gap limit, not of an arbitrary continuous map. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology

/-- No sequence extraction, openness or uniform metric is needed to preserve
surjectivity on this compact set: the complement of a missing point already
tests compact-open convergence. -/
theorem compact_image_survives {X Y I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {l:Filter I} [l.NeBot] {K:Set X} (hK:IsCompact K) {V:Set Y}
    {F:I→C(X,Y)} {g:C(X,Y)} (hg:Tendsto F l (𝓝 g)) (hF:∀ᶠ i in l,V⊆(F i) '' K) :
    V⊆g '' K := by
  intro y hy
  by_contra hn
  have nm : MapsTo g K ({y}:Set Y)ᶜ := fun x hx eq => hn ⟨x,hx,eq⟩
  have ev := hg.eventually (ContinuousMap.eventually_mapsTo hK isClosed_singleton.isOpen_compl nm)
  obtain ⟨i,hi,havoid⟩ := (hF.and ev).exists
  obtain ⟨x,hx,he⟩ := hi hy
  exact havoid hx he

/-- The two coordinate germs may be read in any actual parameter, including a
ramified one. Equality is tested in an injective target chart near their common
value, not assumed across different charts on the entire surface. -/
def AnalyticPairRead {X Y:Type*} [TopologicalSpace X] (h k:X→Y) (x:X) : Prop :=
  ∃ (p:ℂ→X) (A B:ℂ→ℂ),p 0=x ∧ Filter.map p (𝓝 0)=𝓝 x ∧
    AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), h (p z)=k (p z) ↔ A z=B z

theorem chart_coincidence_dichotomy {X Y:Type*} [TopologicalSpace X]
    {h k:X→Y} {x:X} (H:AnalyticPairRead h k x) :
    (∀ᶠ y in 𝓝 x,h y=k y) ∨ ∀ᶠ y in 𝓝 x,h y=k y → y=x := by
  obtain ⟨p,A,B,h0,hop,hA,hB,he⟩ := H
  rcases hA.eventually_eq_or_eventually_ne hB with hg|hg
  · left
    rw [←hop]
    change ∀ᶠ z in 𝓝 (0:ℂ),h (p z)=k (p z)
    filter_upwards [hg,he] with z hz ht using ht.mpr hz
  · right
    rw [←hop]
    change ∀ᶠ z in 𝓝 (0:ℂ),h (p z)=k (p z) → p z=x
    rw [←nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
    exact ⟨(hg.and (he.filter_mono nhdsWithin_le_nhds)).mono (fun _ hz eq => False.elim (hz.1 (hz.2.mp eq))),
      by simp [h0]⟩

theorem charted_coincidence_clopen {X Y:Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {h k:X→Y} (hc:Continuous h) (kc:Continuous k)
    (read:∀x,h x=k x → AnalyticPairRead h k x) : IsClopen (interior {x | h x=k x}) := by
  classical
  let S := {z | h z=k z}
  have cl : IsClosed S := isClosed_eq hc kc
  have dice (x:X) (hx:x∈S) :
      x∈interior S ∨ ∀ᶠ z in 𝓝 x,z∈S → z=x := by
    rw [mem_interior_iff_mem_nhds]
    exact chart_coincidence_dichotomy (read x hx)
  have hc' : IsClosed (interior S) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases H:x∈S
    · rcases dice x H with hz|hz
      · exact False.elim (hx hz)
      filter_upwards [hz] with y Hy hmem
      exact hx ((Hy (interior_subset hmem)) ▸ hmem)
    · exact mem_of_superset (cl.isOpen_compl.mem_nhds H) (compl_subset_compl.mpr interior_subset)
  exact ⟨hc',isOpen_interior⟩

theorem charted_identity_of_germ {X Y:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {h k:X→Y} (hc:Continuous h) (kc:Continuous k)
    (read:∀x,h x=k x → AnalyticPairRead h k x) {a:X} (eq:h =ᶠ[𝓝 a] k) : h=k := by
  have ha : a∈interior {x | h x=k x} := mem_interior_iff_mem_nhds.mpr eq
  have ee := (charted_coincidence_clopen hc kc read).eq_univ ⟨a,ha⟩
  exact funext fun x => interior_subset (s:={w:X | h w=k w}) (show x∈interior {x | h x=k x} from ee ▸ mem_univ x)

/-- The connected identity principle with no chosen global chart. -/
theorem charted_identity_or_isolated {X Y:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {h k:X→Y} (hc:Continuous h) (kc:Continuous k)
    (read:∀x,h x=k x → AnalyticPairRead h k x) :
    h=k ∨ ∀x, h x=k x → ∀ᶠ z in 𝓝 x,h z=k z → z=x := by
  classical
  let S := {z | h z=k z}
  have dice (x:X) (hx:x∈S) :
      x∈interior S ∨ ∀ᶠ z in 𝓝 x,z∈S → z=x := by
    rw [mem_interior_iff_mem_nhds]
    exact chart_coincidence_dichotomy (read x hx)
  have hC : IsClopen (interior S) := charted_coincidence_clopen hc kc read
  by_cases hn : (interior S).Nonempty
  · have ee := hC.eq_univ hn
    exact Or.inl (funext fun x => interior_subset (s:=S) (show x∈interior S from ee ▸ mem_univ x))
  · exact Or.inr fun x hx => (dice x hx).resolve_left (fun H => hn ⟨x,H⟩)

/-- An infinite compact coincidence set forces equality even if the analytic
parameters are never global, their coordinate charts include infinity, or the
parameterization ramifies at a marked point. -/
theorem charted_compact_identity {X Y:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {h k:X→Y} (hc:Continuous h) (kc:Continuous k)
    (read:∀x,h x=k x → AnalyticPairRead h k x)
    {K:Set X} (hK:IsCompact K) (hi:K.Infinite) (hfix:EqOn h k K) : h=k := by
  rcases charted_identity_or_isolated hc kc read with H|H
  · exact H
  exfalso
  apply hi
  apply hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro x hx
  obtain ⟨U,hU,hopen,hxin⟩ := mem_nhds_iff.mp (H x (hfix hx))
  refine ⟨U,hopen,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxin,hx⟩)⟩
  exact fun z hz => hU hz.1 (hfix hz.2)

/-- The concrete adjacent-gap rigidity for an analytic h and a limit g of
maps that each cover the physical oval. -/
theorem compact_oval_gap_identity {X I : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {l:Filter I} [l.NeBot] {K:Set X} (hK:IsCompact K) (hi:K.Infinite)
    {F:I→C(X,X)} {g h:C(X,X)} (hg:Tendsto F l (𝓝 g)) (hF:∀ᶠ i in l,K⊆F i '' K)
    (hfix:h.comp g=g) (read:∀x,h x=x → AnalyticPairRead h id x) : h=ContinuousMap.id X := by
  have cover := compact_image_survives hK hg hF
  have e := charted_compact_identity h.continuous continuous_id read hK hi (fun x hx => by
    obtain ⟨y,_,rfl⟩ := cover hx; exact DFunLike.congr_fun hfix y)
  exact DFunLike.ext _ _ (congrFun e)

#print axioms compact_image_survives
#print axioms charted_compact_identity
#print axioms compact_oval_gap_identity
end KiwiLean.R405.DynamicsCertificate



/-! # The real oval lies in one actual forward-invariant Fatou component
For an open continuous self-map, only the genuine iterate identity and image
of a neighborhood are needed for forward invariance of equicontinuity. In
particular critical points need no inverse branch. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology

def equiLocus {Y:Type*} [MetricSpace Y] (f:Y→Y) : Set Y :=
  {y | EquicontinuousAt (fun n:ℕ => f^[n]) y}

theorem iterate_equi_forward {Y:Type*} [MetricSpace Y] {f:Y→Y} (ho:IsOpenMap f) :
    MapsTo f (equiLocus f) (equiLocus f) := by
  intro x hx
  apply Metric.equicontinuousAt_iff_right.mpr
  intro e he
  let U := {z:Y | ∀ n:ℕ,dist (f^[n] x) (f^[n] z)<e}
  have hu : U∈𝓝 x := Metric.equicontinuousAt_iff_right.mp hx e he
  filter_upwards [ho.image_mem_nhds hu] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  intro n
  exact hz (n+1)

theorem true_fatou_component_invariance {Y:Type*} [MetricSpace Y] [LocallyConnectedSpace Y]
    {f:Y→Y} (hc:Continuous f) (ho:IsOpenMap f)
    {C:Set Y} (cc:IsPreconnected C) {x:Y} (hx:x∈C) (hC:C⊆interior (equiLocus f))
    (hf:MapsTo f C C) : let V := connectedComponentIn (interior (equiLocus f)) x
      IsOpen V ∧ C⊆V ∧ MapsTo f V V := by
  let E := interior (equiLocus f)
  let V := connectedComponentIn E x
  have Eopen : IsOpen E := isOpen_interior
  have eF : f '' E ⊆ E := interior_maximal
    (image_subset_iff.mpr (fun z hz => iterate_equi_forward ho (interior_subset hz))) (ho _ Eopen)
  have covers : C⊆V := cc.subset_connectedComponentIn hx hC
  refine ⟨Eopen.connectedComponentIn,covers,?_⟩
  have target : V=connectedComponentIn E (f x) := connectedComponentIn_eq (covers (hf hx))
  intro z hz
  have mem := hc.continuousOn.mapsTo_connectedComponentIn (hC hx) hz
  change f z∈V
  rw [target]
  exact connectedComponentIn_mono (f x) eF mem

#print axioms iterate_equi_forward
#print axioms true_fatou_component_invariance
end KiwiLean.R405.DynamicsCertificate



/-! # Actual analytic compact-open limits on a marked Fatou component
Original holomorphic iterates form spherical-valued limits a priori. We pass
to complex target coordinates on one genuine source disk, derive holomorphy
from local uniform convergence, use survival of the original compact oval to
prevent constant limits, and use Hurwitz to stay off *every* omitted point.
This upgrades spherical normality to compact-open normality with values in
the original component. No assumed component-valued analytic limit. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Metric Topology Complex
noncomputable section

/-- Only honest local complex parameters are required; their arbitrary values
outside the chart disk are never inspected. -/
structure ComplexSources (X:Type*) [TopologicalSpace X] where
  read : X→ℂ→X
  center : ∀x,read x 0=x
  ontoGerm : ∀x,Filter.map (read x) (𝓝 0)=𝓝 x
  cont : ∀x,ContinuousOn (read x) (ball 0 1)

/-- Ordinary affine coordinate charts suffice, including reciprocal charts on
the actual sphere. -/
structure ComplexTargets (Y:Type*) [TopologicalSpace Y] where
  patch : Y→Set Y
  center : ∀y,y∈patch y
  opens : ∀y,IsOpen (patch y)
  read : Y→Y→ℂ
  cont : ∀y,ContinuousOn (read y) (patch y)
  inj : ∀y,InjOn (read y) (patch y)

def HolomorphicReads {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D:ComplexSources X) (A:ComplexTargets Y) (F:X→Y) : Prop :=
  ∀ x y z,z∈ball (0:ℂ) 1 → F (D.read x z)∈A.patch y →
    AnalyticAt ℂ (A.read y ∘ F ∘ D.read x) z

theorem limit_holomorphic_reads {X Y:Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] (D:ComplexSources X) (A:ComplexTargets Y)
    {F:ℕ→C(X,Y)} {g:C(X,Y)} (hF:∀ᶠ n in atTop,HolomorphicReads D A (F n))
    (lim:Tendsto F atTop (𝓝 g)) : HolomorphicReads D A g := by
  intro x y z hz hv
  have lu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp lim
  have pull := (lu.tendstoLocallyUniformlyOn (s:=univ)).comp (D.read x) (mapsTo_univ _ _) (D.cont x)
  obtain ⟨r,hr,hB,_,hFn,hcomp⟩ := common_target_chart_disk isOpen_ball hz (A.opens y)
    (g.continuous.comp_continuousOn (D.cont x)) hv pull (A.read y) (A.cont y)
  have he : ∀ᶠ n in atTop,DifferentiableOn ℂ (A.read y ∘ (F n) ∘ D.read x) (ball z r) :=
    (hF.and hFn).mono fun n ht w hw => (ht.1 x y w (hB hw) (ht.2 hw)).differentiableAt.differentiableWithinAt
  exact ((hcomp.differentiableOn he isOpen_ball).analyticOnNhd isOpen_ball) _ (mem_ball_self hr)

theorem local_pair_of_reads {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D:ComplexSources X) (A:ComplexTargets Y) {h k:C(X,Y)}
    (hh:HolomorphicReads D A h) (hk:HolomorphicReads D A k) {x:X} (eq:h x=k x) :
    AnalyticPairRead h k x := by
  let y := h x
  have hp : Tendsto (D.read x) (𝓝 0) (𝓝 x) := (D.ontoGerm x).le
  have h₁ := ((h.continuous.continuousAt.tendsto.comp hp).eventually ((A.opens y).mem_nhds (A.center y)))
  have hy : k x∈A.patch y := eq ▸ A.center y
  have h₂ := ((k.continuous.continuousAt.tendsto.comp hp).eventually ((A.opens y).mem_nhds hy))
  refine ⟨D.read x,A.read y ∘ h ∘ D.read x,A.read y ∘ k ∘ D.read x,D.center x,D.ontoGerm x,
    hh x y 0 (mem_ball_self zero_lt_one) (by rw [D.center]; exact A.center y),
    hk x y 0 (mem_ball_self zero_lt_one) (by rw [D.center]; exact hy),?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  exact ⟨fun it => congrArg (A.read y) it,(A.inj y ht ht' ·)⟩

theorem const_holomorphic_reads {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D:ComplexSources X) (A:ComplexTargets Y) (y:Y) : HolomorphicReads D A (fun _ => y) :=
  by
    intro x i t _ _
    change AnalyticAt ℂ (fun _:ℂ => A.read i y) t
    exact analyticAt_const

/-- Each new limit remains in the original range purely from the component's
actual complex source and target charts and two distinct survived values.
All topology is measured in the ambient (possibly spherical) target. -/
theorem analytic_limit_range {X Y:Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [MetricSpace Y] [ProperSpace Y]
    (D:ComplexSources X) (A:ComplexTargets Y) {V:Set Y} {F:ℕ→C(X,Y)} {g:C(X,Y)}
    (hF:∀ᶠ n in atTop,HolomorphicReads D A (F n)) (lim:Tendsto F atTop (𝓝 g))
    (hW:∀ᶠ n in atTop,∀x,F n x∈V) {K:Set X} (hK:IsCompact K) {T:Set Y} (hT:T.Nontrivial)
    (onto:∀ᶠ n in atTop,T⊆F n '' K) : (∀ x,g x∈V) ∧ HolomorphicReads D A g := by
  have hg := limit_holomorphic_reads D A hF lim
  refine ⟨?_,hg⟩
  intro x
  by_contra hv
  let v := g x
  have nonconst : ¬∀ᶠ t in 𝓝 (0:ℂ),g (D.read x t)=v := by
    intro eq
    have hgerm : g =ᶠ[𝓝 x] fun _ => v := by
      rw [←D.ontoGerm x]; exact eq
    let k : C(X,Y) := ContinuousMap.const X v
    have e : (g:X→Y)=k := charted_identity_of_germ g.continuous k.continuous
      (fun p hp => local_pair_of_reads D A hg (const_holomorphic_reads D A v) hp) hgerm
    have H := compact_image_survives hK lim onto
    obtain ⟨u,hu,w,hw,huw⟩ := hT
    obtain ⟨a,_,ha⟩ := H hu
    obtain ⟨b,_,hb⟩ := H hw
    exact huw (ha.symm.trans ((congrFun e a).trans ((congrFun e b).symm.trans hb)))
  have lu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp lim
  have pull := (lu.tendstoLocallyUniformlyOn (s:=univ)).comp (D.read x) (mapsTo_univ _ _) (D.cont x)
  have miss : ∀ᶠ n in atTop,∀t∈ball (0:ℂ) 1,F n (D.read x t)≠v := hW.mono (by
    intro n H t _ eq
    have hz := H (D.read x t)
    rw [eq] at hz
    exact hv hz)
  have ne := charted_limit_avoids (a:=(0:ℂ)) isOpen_ball (mem_ball_self zero_lt_one)
    (g.continuous.comp_continuousOn (D.cont x)) pull (A.opens v) (A.center v) (A.read v) (A.cont v) (A.inj v)
    (hF.mono fun n H t ht hP => H x v t ht hP) miss nonconst
  exact ne (congrArg g (D.center x))

/-- If the original self-maps converge as sphere-valued maps, their compatible
limit as actual self-maps now exists and is holomorphic, not just continuous. -/
theorem genuine_component_limit {Y:Type*} [MetricSpace Y] [ProperSpace Y] {V:Set Y}
    [PreconnectedSpace V] [WeaklyLocallyCompactSpace V] (D:ComplexSources V) (A:ComplexTargets Y)
    {f:ℕ→C(V,V)} {G:C(V,Y)} {F:ℕ→C(V,Y)}
    (hF:∀n,F n=(ContinuousMap.subtypeVal V).comp (f n))
    (hhol:∀ᶠ n in atTop,HolomorphicReads D A (F n)) (lim:Tendsto F atTop (𝓝 G))
    {K:Set V} (hK:IsCompact K) {T:Set Y} (hT:T.Nontrivial) (onto:∀ᶠ n in atTop,T⊆F n '' K) :
    ∃ g:C(V,V),Tendsto f atTop (𝓝 g) ∧ G=(ContinuousMap.subtypeVal V).comp g ∧
      HolomorphicReads D A (fun x => (g x:Y)) := by
  obtain ⟨hn,ha⟩ := analytic_limit_range D A hhol lim
    (Eventually.of_forall fun n x => by rw [hF]; exact (f n x).2) hK hT onto
  let g : C(V,V) := ⟨fun x => ⟨G x,hn x⟩,G.continuous.subtype_mk _⟩
  refine ⟨g,?_,rfl,ha⟩
  apply (ContinuousMap.isInducing_postcomp (ContinuousMap.subtypeVal V) IsInducing.subtypeVal).tendsto_nhds_iff.mpr
  change Tendsto (fun n => (ContinuousMap.subtypeVal V).comp (f n)) atTop (𝓝 G)
  exact lim.congr' (Eventually.of_forall hF)

#print axioms limit_holomorphic_reads
#print axioms analytic_limit_range
#print axioms genuine_component_limit
end
end KiwiLean.R405.DynamicsCertificate



/-! # Recurrent analytic automorphism of the genuine component
The normal-family assumption concerns the original sphere-valued iterates
only. A single physical self-map covering an infinite compact oval yields a
cofinal subsequence converging to the identity and an *analytic* two-sided
inverse on the entire connected component. No assumed component-valued
subsequences, nonconstant limits, periodic Fatou classification, compact
semigroup, or arbitrary continuous-map rigidity. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology
noncomputable section

theorem iterates_cover_oval {X:Type*} [TopologicalSpace X] (f:C(X,X))
    {K:Set X} (onto:K⊆f '' K) (n:ℕ) : K⊆iterMap f n '' K := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨x,hx,rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := ih hx
    obtain ⟨z,hz,rfl⟩ := onto hy
    refine ⟨z,hz,?_⟩
    rw [iterMap_add,iterMap_one]; rfl

theorem genuine_fatou_recurrent_automorphism {Y:Type*} [MetricSpace Y] [ProperSpace Y] {V:Set Y}
    [PreconnectedSpace V] [LocallyCompactSpace V]
    (D:ComplexSources V) (A:ComplexTargets Y) (f:C(V,V)) {K:Set V}
    (hK:IsCompact K) (hi:K.Infinite) (onto:K⊆f '' K)
    (hol:∀ n,HolomorphicReads D A ((ContinuousMap.subtypeVal V).comp (iterMap f n)))
    (normal:∀ u:ℕ→ℕ,Tendsto u atTop atTop → ∃ φ:ℕ→ℕ, StrictMono φ ∧ ∃ g:C(V,Y),
      Tendsto (fun n => (ContinuousMap.subtypeVal V).comp (iterMap f (u (φ n)))) atTop (𝓝 g)) :
    (∃ m:ℕ→ℕ,Tendsto m atTop atTop ∧
      Tendsto (fun n => iterMap f (m n)) atTop (𝓝 (ContinuousMap.id V))) ∧
    ∃ (v:ℕ→ℕ) (g:C(V,V)), Tendsto v atTop atTop ∧
      Tendsto (fun n => iterMap f (v n)) atTop (𝓝 g) ∧
      HolomorphicReads D A ((ContinuousMap.subtypeVal V).comp g) ∧
      g.comp f=ContinuousMap.id V ∧ f.comp g=ContinuousMap.id V := by
  let i := ContinuousMap.subtypeVal V
  have Kcover := iterates_cover_oval f onto
  have nt : (i '' K).Nontrivial := hi.nontrivial.image Subtype.val_injective
  have orig (n:ℕ) : i '' K ⊆ (i.comp (iterMap f n)) '' K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Kcover n hx
    exact ⟨z,hz,rfl⟩
  have inside (u:ℕ→ℕ) (hu:Tendsto u atTop atTop) :
      ∃ (φ:ℕ→ℕ),StrictMono φ ∧ ∃ g:C(V,V),Tendsto (fun n => iterMap f (u (φ n))) atTop (𝓝 g) := by
    obtain ⟨φ,hφ,g,hg⟩ := normal u hu
    obtain ⟨g',hg',_⟩ := genuine_component_limit D A
      (f:=fun n => iterMap f (u (φ n)))
      (F:=fun n => i.comp (iterMap f (u (φ n)))) (fun _ => rfl)
      (Eventually.of_forall fun n => hol (u (φ n))) hg hK nt (Eventually.of_forall fun n => orig _)
    exact ⟨φ,hφ,g',hg'⟩
  have limitHol (v:ℕ→ℕ) (h:C(V,V)) (hh:Tendsto (fun n => iterMap f (v n)) atTop (𝓝 h)) :
      HolomorphicReads D A (i.comp h) := by
    have H := (ContinuousMap.continuous_postcomp i).continuousAt.tendsto.comp hh
    exact limit_holomorphic_reads D A (Eventually.of_forall fun n => hol (v n)) H
  have idHol : HolomorphicReads D A i := by
    simpa [i] using hol 0
  have rig (u v:ℕ→ℕ) (g h:C(V,V)) (_hu:Tendsto u atTop atTop) (_hv:Tendsto v atTop atTop)
      (hg:Tendsto (fun n => iterMap f (u n)) atTop (𝓝 g))
      (hh:Tendsto (fun n => iterMap f (v n)) atTop (𝓝 h))
      (hfix:h.comp g=g) : h=ContinuousMap.id V := by
    have cover := compact_image_survives hK hg (Eventually.of_forall fun n => Kcover (u n))
    have fix : EqOn (i.comp h) i K := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := cover hx
      exact congrArg i (DFunLike.congr_fun hfix z)
    have H := charted_compact_identity (i.comp h).continuous i.continuous
      (fun x hx => local_pair_of_reads D A (limitHol v h hh) idHol hx) hK hi fix
    exact DFunLike.ext _ _ fun x => Subtype.ext (congrFun H x)
  obtain ⟨m,hm,hr⟩ := compactOpen_recurrence_two_limits f inside rig
  obtain ⟨v,g,hv,hg,hl,hr'⟩ := automorphism_from_predecessor_limit f inside hm hr
  exact ⟨⟨m,hm,hr⟩,v,g,hv,hg,limitHol v g hg,hl,hr'⟩

#print axioms iterates_cover_oval
#print axioms genuine_fatou_recurrent_automorphism
end
end KiwiLean.R405.DynamicsCertificate



/-! # The component chosen from the original marked sphere
We do not choose an invariant domain or presume normality on it. Start with
the marked connected compact curve, the original sphere map and local normal
windows there. Its actual maximal Fatou component is invariant, the original
iterates restrict to it, and they recur to the identity with analytic inverse. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology

theorem normal_curve_in_fatou_interior {Y:Type*} [MetricSpace Y] (f:C(Y,Y)) {C:Set Y}
    (loc:∀ x∈C,∃ U∈𝓝 x,∀ seq:ℕ→ℕ, ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ g:Y→Y,
      TendstoLocallyUniformlyOn (fun n => (iterMap f (seq (φ n)):Y→Y)) g atTop U) :
    C⊆ interior (equiLocus f) := by
  intro x hx
  obtain ⟨U,hu,norm⟩ := loc x hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [interior_mem_nhds.mpr hu] with y hy
  exact normal_neighborhood_equicontinuousAt (iterMap f) (mem_interior_iff_mem_nhds.mp hy) norm

def retainedComponentMap {Y:Type*} [TopologicalSpace Y] (f:C(Y,Y)) {V:Set Y}
    (h:MapsTo f V V) : C(V,V) :=
  ⟨fun z => ⟨f z,h z.2⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem retained_iterates_are_original {Y:Type*} [TopologicalSpace Y] (f:C(Y,Y)) {V:Set Y}
    (h:MapsTo f V V) (n:ℕ) (z:V) : ((iterMap (retainedComponentMap f h) n z:V):Y)=f^[n] (z:Y) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (((retainedComponentMap f h)^[n] (retainedComponentMap f h z):V):Y)=f^[n] (f z)
    exact ih _

/-- All analytic test assumptions concern actual iterates in the original
target. The output inverse is continuous on the full component and its
original target-chart reads are analytic. -/
theorem actual_marked_component_recurrence {Y:Type*} [MetricSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [LocallyConnectedSpace Y] (f:C(Y,Y)) (fo:IsOpenMap f)
    {C:Set Y} (cc:IsPreconnected C) (ck:IsCompact C) (ci:C.Infinite) {x:Y} (hx:x∈C)
    (inv:f '' C=C) (loc:∀ a∈C,∃ U∈𝓝 a,∀ seq:ℕ→ℕ, ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ g:Y→Y,
      TendstoLocallyUniformlyOn (fun n => (iterMap f (seq (φ n)):Y→Y)) g atTop U)
    (D:ComplexSources (connectedComponentIn (interior (equiLocus f)) x)) (A:ComplexTargets Y)
    (hol:∀ n,HolomorphicReads D A (fun y => f^[n] (y:Y))) :
    let V := connectedComponentIn (interior (equiLocus f)) x
    ∃ pres:MapsTo f V V,
      (∃ m:ℕ→ℕ,Tendsto m atTop atTop ∧
        Tendsto (fun n => iterMap (retainedComponentMap f pres) (m n)) atTop (𝓝 (ContinuousMap.id V))) ∧
      ∃ (v:ℕ→ℕ) (g:C(V,V)),Tendsto v atTop atTop ∧
        Tendsto (fun n => iterMap (retainedComponentMap f pres) (v n)) atTop (𝓝 g) ∧
        HolomorphicReads D A ((ContinuousMap.subtypeVal V).comp g) ∧
        g.comp (retainedComponentMap f pres)=ContinuousMap.id V ∧
        (retainedComponentMap f pres).comp g=ContinuousMap.id V := by
  let V := connectedComponentIn (interior (equiLocus f)) x
  have Ksub := normal_curve_in_fatou_interior f loc
  have H := true_fatou_component_invariance f.continuous fo cc hx Ksub (mapsTo_iff_image_subset.mpr inv.le)
  obtain ⟨vo,cV,pres⟩ := H
  let : PreconnectedSpace V := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  let : LocallyCompactSpace V := vo.locallyCompactSpace
  let i := ContinuousMap.subtypeVal V
  let F := retainedComponentMap f pres
  let K := ((↑):V→Y) ⁻¹' C
  have im : ((↑):V→Y) '' K=C := by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact hw
    · exact fun hz => ⟨⟨z,cV hz⟩,hz,rfl⟩
  have hk : IsCompact K := IsInducing.subtypeVal.isCompact_iff.mpr (im ▸ ck)
  have hin : K.Infinite := fun H => ci (im ▸ H.image Subtype.val)
  have kon : K⊆F '' K := by
    intro w hw
    obtain ⟨z,hz,hzw⟩ := inv.ge hw
    exact ⟨⟨z,cV hz⟩,hz,Subtype.ext hzw⟩
  have same (n:ℕ) : (i.comp (iterMap F n):V→Y)=(fun z:V => f^[n] (z:Y)) :=
    funext (retained_iterates_are_original f pres n)
  have raw (n:ℕ) : HolomorphicReads D A (i.comp (iterMap F n)) := (same n) ▸ hol n
  have equ : Equicontinuous (fun n:ℕ => (i.comp (iterMap F n):V→Y)) := by
    intro y
    have H := (interior_subset (connectedComponentIn_subset _ _ y.2) : (y:Y)∈equiLocus f)
    apply Metric.equicontinuousAt_iff.mpr
    intro e he
    obtain ⟨d,hd,ctl⟩ := Metric.equicontinuousAt_iff.mp H e he
    refine ⟨d,hd,?_⟩
    intro z hz n
    simpa only [same] using ctl z hz n
  exact ⟨pres,genuine_fatou_recurrent_automorphism D A F hk hin kon raw
    (fun u _ => compact_open_limit_of_equicontinuity (fun n => i.comp (iterMap F n)) equ u)⟩

#print axioms normal_curve_in_fatou_interior
#print axioms retained_iterates_are_original
#print axioms actual_marked_component_recurrence
end KiwiLean.R405.DynamicsCertificate
