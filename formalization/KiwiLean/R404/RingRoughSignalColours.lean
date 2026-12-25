import KiwiLean.R404.RingRoughSignalPositive

/-! At mesh k, put the first k observations ahead of every site
colour. Decoding the tail recovers the entire input exactly. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped Classical Topology

def siteAt (j : ℕ) := (Encodable.decode (α:=Site) j).getD 0

def record (E : ℕ → Signal) (k : ℕ) (ω : Config) : Tape :=
  fun i => if i < k then answers E k ω i else ω (siteAt (i-k))

def colours (k : ℕ) (v : Tape) : Config := fun x => v (k + Encodable.encode x)

theorem colours_record (E : ℕ → Signal) (k : ℕ) (ω : Config) :
    colours k (record E k ω) = ω := by
  ext x
  rw [colours,record,ite_eq_right (by omega),Nat.add_sub_cancel_left,siteAt,Encodable.encodek];rfl

theorem colours_measurable (k : ℕ) : Measurable (colours k) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem record_measurable {E : ℕ → Signal} (meas : ∀ i k, MeasurableSet (E i k)) (k : ℕ) :
    Measurable (record E k) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < k
  · simp only [record,h,ite_true,answers]
    have eq : (fun ω => decide (ω ∈ E i k)) =
        (fun ω => if ω ∈ E i k then true else false) := by
      ext ω
      by_cases hw : ω ∈ E i k <;> simp [hw]
    rw [eq]
    exact Measurable.ite (meas i k) measurable_const measurable_const
  simpa only [record,h,ite_false] using (measurable_pi_apply (siteAt (i-k)) :
    Measurable (fun ω : Config => ω (siteAt (i-k))))

def joint (E : ℕ → Signal) (k : ℕ) := (siteLaw critical).map (record E k)

theorem joint_prob {E : ℕ → Signal} (meas : ∀ i k, MeasurableSet (E i k)) (k : ℕ) :
    IsProbabilityMeasure (joint E k) := by
  constructor
  rw [joint,Measure.map_apply (record_measurable meas k) MeasurableSet.univ,preimage_univ,
    measure_univ]

theorem joint_limit {S : Set Signal} (prices : PositivePrices S)
    {E : ℕ → Signal} (mem : ∀ i, E i ∈ S) (meas : ∀ i k, MeasurableSet (E i k)) :
    PrefixLimits (joint E) := by
  intro n u
  obtain ⟨p,lim⟩ := signed_prices prices mem meas n u ∅ (by simp)
  refine ⟨p,lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop n] with k large
  have eq : record E k ⁻¹' word n u = answers E k ⁻¹' word n u := by
    ext ω
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [record,ite_eq_left (hj.trans_le large)]
  rw [joint,Measure.real,Measure.real,Measure.map_apply (record_measurable meas k) (word_measurable ..),eq,
    show common ∅ k = univ by ext; simp [common],univ_inter]

#print axioms joint_limit
end KiwiLean.R404.GPSRoom.Signals
