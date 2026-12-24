import KiwiLean.R404.Dec23GPSUnmarkedSupportRecords

/-! No assumption at impossible coarse radii: genuine mesh records need
have full measure only eventually. The weak mapping result holds along
arbitrary real mesh/observation parameter nets with a countable base. -/
noncomputable section
open Real Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSRead
variable {X B K:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [CompactSpace B]
theorem cofinal_weak_records {l:Filter K} [l.IsCountablyGenerated]
    (p:K→ProbabilityMeasure (X×B)) (m:ProbabilityMeasure X)
    (first:Tendsto (fun n=>(p n).map Prod.fst) l (𝓝 m))
    (f:X→B) (mf:Measurable f) (good:Set X) (pg:(m:Measure X) goodᶜ=0)
    (S:K→Set (X×B)) (full:∀ᶠ n in l,(p n:Measure (X×B)) (S n)ᶜ=0)
    (stable:∀x∈good,∀b:B,∀j:ℕ→K,Tendsto j atTop l→∀v:ℕ→X×B,
      (∀k,v k∈S (j k))→Tendsto v atTop (𝓝 (x,b))→b=f x):
    Tendsto p l (𝓝 (m.map (fun x=>(x,f x)))):=by
  apply Filter.tendsto_of_subseq_tendsto
  intro n sub
  obtain ⟨N,hn⟩:=eventually_atTop.mp (sub.eventually full)
  let r:=fun k:ℕ=>n (k+N)
  have div:Tendsto r atTop l:=sub.comp (tendsto_add_atTop_nat N)
  refine ⟨fun k=>k+N,weak_record_read (fun k=>p (r k)) m (first.comp div) f mf good pg
       (fun k=>S (r k)) (fun k=>hn (k+N) (by omega)) ?_⟩
  intro x hx b j un v actual limit
  exact stable x hx b (r ∘ j) (div.comp un) v actual limit
#print axioms cofinal_weak_records
end KiwiLean.R404.GPSRead
