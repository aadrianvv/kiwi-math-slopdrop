import KiwiLean.R404.Dec23AveragedMeasuredClusters

/-! The finite matching support is selected purely geometrically, before
the target volume band is read: some site in the observation cell sees
radius in [s,m). This is an ordinary unmarked ensemble of finite components,
not a condition involving a mass probability or tail amplitude. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology Classical BigOperators

def visibleComponents (ω:Config) (A:Finset Site) (s m:ℕ):Finset (Set Site):=
  (A.image (spatialCluster ω)).filter (fun C=>∃z∈A,z∈C ∧ (∃y∈C,s≤latticeDist z y) ∧ (∀y∈C,latticeDist z y<m))

theorem visibleComponent_genuinely_finite {ω:Config}{A:Finset Site}{s m:ℕ}{C:Set Site}
    (mem:C∈visibleComponents ω A s m):C.Finite ∧ C.Nonempty:=by
  obtain ⟨_,z,_,hz,_,cut⟩:=Finset.mem_filter.mp mem
  exact ⟨(finite_boxAround z m).subset (fun y hy=>(cut y hy).le),⟨z,hz⟩⟩

theorem actual_area_vanishes_for_invisible {R:ℝ}(rp:0<R)(center:Site){n:ℕ}(np:0<n)(t m u v:ℕ)
    (ω:Config) (C:Set Site) (member:C∈(reservoirCore center t).image (spatialCluster ω))
    (miss:C∉visibleComponents ω (reservoirCore center t) (3*t) m):
    actualComponentArea R center n t m u v C=0:=by
  have E:=site_count_from_component_area rp center np t m u v C
  have zero:(∑z∈reservoirCore center t,if z∈C then trimmedComponent u v m (3*t) C z else 0)=0:=by
    apply Finset.sum_eq_zero
    intro z hz
    by_cases inC:z∈C
    · rw [if_pos inC]
      exact if_neg (fun H=>miss (Finset.mem_filter.mpr ⟨member,z,hz,inC,H.2.2.2,
        fun y hy=>lt_of_not_ge (fun far=>H.2.2.1 ⟨y,hy,far⟩)⟩))
    · exact if_neg inC
  rw [zero,eq_comm,mul_eq_zero] at E
  exact_mod_cast E.resolve_left (Nat.cast_pos.mpr np).ne'

/-- The factor, summands, finite collection and viewing point are all fixed
by the lattice configuration. This equality is suitable for direct use with
a sample-by-sample, order-independent cluster-matching theorem. -/
theorem trimmed_area_eq_visible_ensemble (ω:Config)(center:Site){n:ℕ}(np:0<n)(t m u v:ℕ)
    (low:n≤u) (hi:v≤2*n):
    let R:=volumeRadius n
    let A:=reservoirCore center t
    cellAverage ((n:ℝ)^(5/91:ℝ)) A (trimmedMacroMass n m t u v) ω =
      R^2/(A.card:ℝ)*∑C∈visibleComponents ω A (3*t) m,(actualComponentArea R center n t m u v C:ℝ):=by
  intro R A
  rw [real_trimmed_area_identity _ _ np _ _ _ _ low hi]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro C hC absent
  rw [actual_area_vanishes_for_invisible (volumeRadius_pos np) center np t m u v ω C hC absent,NNReal.coe_zero]

#print axioms visibleComponent_genuinely_finite
#print axioms trimmed_area_eq_visible_ensemble
end KiwiLean.R404.Triangular.RecordCross
end
