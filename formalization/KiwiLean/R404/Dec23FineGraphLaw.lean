import KiwiLean.R404.Dec23GPSCofinalRecordRead
/-! Uniqueness of a fine-mesh geometric companion and joint weak convergence
from its first marginal only. The companion is constructed as a Borel map
using a compact graph; no independence or convergence of sample paths is
given. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology

variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]

def fineGraph (W:ℝ→Set (X×Y)):Set (X×Y):=⋂n:ℕ,closure (⋃R:ℝ,⋃(_:(n:ℝ)≤R),W R)
theorem closed_fineGraph (W:ℝ→Set (X×Y)):IsClosed (fineGraph W):=isClosed_iInter (fun _=>isClosed_closure)

theorem graph_approx {W:ℝ→Set (X×Y)}{x:X×Y}(hx:x∈fineGraph W)(n:ℕ){r:ℝ}(rp:0<r):
    ∃R:ℝ,(n:ℝ)≤R ∧ ∃v∈W R,dist v x<r:=by
  obtain ⟨z,hu,h⟩:=Metric.mem_closure_iff.mp (mem_iInter.mp hx n) r rp
  obtain ⟨R,big,hit⟩:=mem_iUnion₂.mp hu
  exact ⟨R,big,z,hit,(dist_comm _ _).trans_lt h⟩

theorem limit_fineGraph {W:ℝ→Set (X×Y)}{R:ℕ→ℝ}{v:ℕ→X×Y}{u:X×Y}
    (un:Tendsto R atTop atTop)(actual:∀k,v k∈W (R k))(lim:Tendsto v atTop (𝓝 u)):u∈fineGraph W:=by
  apply mem_iInter.mpr
  intro n
  apply mem_closure_of_tendsto lim
  filter_upwards [un.eventually (eventually_ge_atTop (n:ℝ))] with k big
  exact mem_iUnion₂.mpr ⟨R k,big,actual k⟩

def asymptotic_uniform (W:ℝ→Set (X×Y)):Prop:=
  ∀d>0,∃r>0,∃n:ℕ,∀R:ℝ,(n:ℝ)≤R→∀S:ℝ,(n:ℝ)≤S→∀u∈W R,∀v∈W S,dist u.1 v.1<r→dist u.2 v.2<d

theorem fine_unique {W:ℝ→Set (X×Y)}(uniform:asymptotic_uniform W){x:X}{y z:Y}
    (xy:(x,y)∈fineGraph W)(xz:(x,z)∈fineGraph W):y=z:=by
  by_contra diff
  let d:=dist y z
  have dp:0<d:=dist_pos.mpr diff
  obtain ⟨r,rp,n,H⟩:=uniform (d/3) (by positivity)
  let a:=min (r/3) (d/4)
  have ap:0<a:=lt_min (by positivity) (by positivity)
  obtain ⟨R,nR,u,hu,near⟩:=graph_approx xy n ap
  obtain ⟨S,nS,v,hv,near'⟩:=graph_approx xz n ap
  have ux:=((le_max_left _ _).trans_lt near : dist u.1 x<a)
  have vx:=((le_max_left _ _).trans_lt near' : dist v.1 x<a)
  have uy:=((le_max_right _ _).trans_lt near : dist u.2 y<a)
  have vz:=((le_max_right _ _).trans_lt near' : dist v.2 z<a)
  have ar:a≤r/3:=min_le_left _ _
  have ad:a≤d/4:=min_le_right _ _
  have small:dist u.1 v.1<r:=by
    have tr:=dist_triangle u.1 x v.1;rw [dist_comm x v.1] at tr
    linarith only [tr,ux,vx,ar,rp]
  have low:=H R nR S nS u hu v hv small
  have whole:=dist_triangle4 y u.2 v.2 z
  rw [dist_comm y u.2] at whole
  change d≤_ at whole
  linarith only [whole,uy,vz,ad,low,dp]

theorem measurable_companion [CompactSpace X] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {K:Set (X×Y)}(closedK:IsClosed K)(single:∀x y z,(x,y)∈K→(x,z)∈K→y=z):
    ∃f:X→Y,Measurable f ∧ ∀x y,(x,y)∈K→f x=y:=by
  classical
  let base:Y:=Classical.choice ‹Nonempty Y›
  let f:=fun x:X=>if h:∃y,(x,y)∈K then h.choose else base
  have hits (x:X)(y:Y)(hit:(x,y)∈K):f x=y:=by
    have ex:∃y,(x,y)∈K:=⟨y,hit⟩
    change (if h:∃y,(x,y)∈K then h.choose else base)=y
    rw [dite_eq_left ex];exact single _ _ _ ex.choose_spec hit
  let W:=Prod.fst '' K
  have wc:IsClosed W:=(closedK.isCompact.image continuous_fst).isClosed
  refine ⟨f,measurable_of_isClosed (fun S cs=>?_ ),hits⟩
  let A:=Prod.fst '' (K∩Prod.snd ⁻¹' S)
  have ac:IsClosed A:=((closedK.inter (cs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  have id:f ⁻¹' S=A ∪ (if base∈S then Wᶜ else ∅):=by
    ext x;constructor
    · intro fx
      by_cases existsK:∃y,(x,y)∈K
      · obtain ⟨y,h⟩:=existsK;exact Or.inl ⟨(x,y),⟨h,hits x y h ▸ fx⟩,rfl⟩
      · have val:f x=base:=by dsimp only [f];rw [dite_eq_right existsK]
        have bs:base∈S:=val ▸ fx
        refine Or.inr ?_;rw [ite_eq_left bs]
        rintro ⟨⟨a,b⟩,h,rfl⟩;exact existsK ⟨b,h⟩
    · rintro (⟨⟨a,b⟩,⟨h,s⟩,rfl⟩|out)
      · exact (hits a b h).symm ▸ s
      · by_cases bs:base∈S
        · rw [ite_eq_left bs] at out
          have ex:¬∃y,(x,y)∈K:=fun ⟨y,h⟩=>out ⟨(x,y),h,rfl⟩
          change (if h:∃y,(x,y)∈K then h.choose else base)∈S
          rwa [dite_eq_right ex]
        · simp only [ite_eq_right bs,notMem_empty] at out
  rw [id];apply ac.measurableSet.union
  split_ifs
  · exact wc.isOpen_compl.measurableSet
  · exact MeasurableSet.empty

theorem weak_pair_of_first [CompactSpace X] [CompactSpace Y] [Nonempty Y]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {W:ℝ→Set (X×Y)}(uniform:asymptotic_uniform W)(p:ℝ→ProbabilityMeasure (X×Y))(m:ProbabilityMeasure X)
    (first:Tendsto (fun R=>(p R).map Prod.fst) atTop (𝓝 m))(realized:∀ᶠ R:ℝ in atTop,(p R:Measure (X×Y)) (W R)ᶜ=0):
    ∃f:X→Y,Measurable f ∧ Tendsto p atTop (𝓝 (m.map (fun x=>(x,f x)))):=by
  obtain ⟨f,mf,graph⟩:=measurable_companion (closed_fineGraph W) (fun _ _ _=>fine_unique uniform)
  refine ⟨f,mf,GPSRead.cofinal_weak_records p m first f mf univ (by simp) W realized ?_⟩
  intro x _ y R un v actual lim
  exact (graph _ _ (limit_fineGraph un actual lim)).symm
#print axioms fine_unique
#print axioms measurable_companion
#print axioms weak_pair_of_first
end KiwiLean.R404.SquareDuality