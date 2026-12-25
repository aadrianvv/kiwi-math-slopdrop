import KiwiLean.R404.RingRoughAtlasSnapshot

/-! Prefix cylinders of a countable Boolean experiment determine its
law. We will apply this both to critical colours and to ordinary paths
read from those same colours. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter MeasurableSpace
open scoped Classical Topology

abbrev Tape := ℕ → Bool
def word (n : ℕ) (u : Tape) := {v : Tape | ∀ j < n, v j = u j}
def extend {n : ℕ} (u : Fin n → Bool) : Tape :=
  fun i => if h : i < n then u ⟨i,h⟩ else false

theorem word_eq {n : ℕ} {u v : Tape} (eq : v ∈ word n u) : word n v = word n u := by
  ext w
  exact forall_congr' fun j => forall_congr' fun h => by rw [eq j h]

theorem word_measurable (n : ℕ) (u : Tape) : MeasurableSet (word n u) := by
  have eq : word n u = ⋂ j, ⋂ _ : j < n, {v : Tape | v j = u j} := by ext; simp [word]
  rw [eq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_singleton _).preimage (measurable_pi_apply j)

theorem cylinder_union {α : Type*} (f : α → Tape) (j : ℕ) (B : Set Bool) :
    {z | f z j ∈ B} =
      ⋃ u : {u : Fin (j+1) → Bool // u (Fin.last j) ∈ B}, f ⁻¹' word (j+1) (extend u.val) := by
  ext z
  constructor
  · intro hit
    refine mem_iUnion.mpr ⟨⟨fun i => f z i.val,hit⟩,?_⟩
    intro k hk
    simp [extend,hk]
  intro hit
  obtain ⟨u,h⟩ := mem_iUnion.mp hit
  have eq : f z j = u.val (Fin.last j) := by
    exact (h j (Nat.lt_succ_self j)).trans (dite_eq_left (Nat.lt_succ_self j))
  change f z j ∈ B
  rw [eq]
  exact u.property

theorem measurable_of_words {α : Type*} [MeasurableSpace α] {f : α → Tape}
    (h : ∀ n u, MeasurableSet (f ⁻¹' word n u)) : Measurable f := by
  refine Measurable.of_eval fun j B _ => ?_
  change MeasurableSet {z | f z j ∈ B}
  rw [cylinder_union]
  exact MeasurableSet.iUnion fun _ => h ..

def words : Set (Set Tape) := {s | ∃ n u, s = word n u}

theorem generate_words : (inferInstance : MeasurableSpace Tape) = generateFrom words := by
  apply le_antisymm
  · have hm := @measurable_of_words Tape (generateFrom words) id
      (fun n u => measurableSet_generateFrom (s:=words) ⟨n,u,rfl⟩)
    simpa using measurable_iff_comap_le.mp hm
  apply generateFrom_le
  rintro _ ⟨n,u,rfl⟩
  exact word_measurable n u

theorem prefix_ext {μ ν : Measure Tape} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n u, μ (word n u) = ν (word n u)) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite words generate_words _ _ (by simp)
  · rintro _ ⟨n,u,rfl⟩ _ ⟨m,v,rfl⟩ ⟨w,hw,hv⟩
    refine ⟨max n m,w,?_⟩
    rw [← word_eq hw,← word_eq hv]
    ext x; simp only [word,mem_inter_iff,mem_ofPred_eq,lt_max_iff]; aesop
  · rintro _ ⟨n,u,rfl⟩
    exact h n u

#print axioms prefix_ext
end KiwiLean.R404.GPSRoom.Signals
