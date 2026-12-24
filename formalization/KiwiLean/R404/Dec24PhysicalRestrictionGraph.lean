import KiwiLean.R404.Dec23GPSHereditaryMetric
/-! Identifying the restriction on the closure of actual finite records
requires only a *one-sided* geometric guard on arbitrary embedded harder
squares. No lower-order comparison for two arbitrary, simultaneously
perturbed square embeddings is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSHereditary
open Set TopologicalSpace Filter
open scoped Topology
variable {N E : Type*} [TopologicalSpace N] [TopologicalSpace E]
    {r : N → N → Prop} {R : E → E → Prop} [Approximating r]

theorem closure_physical_reads (e : N → E) (ce : Continuous e) (K : Set (State R × State r))
    (pointwise : ∀ z ∈ K, ∀ q, q ∈ z.2.crossed → e q ∈ z.1.crossed)
    (guard : ∀ q Q, r q Q → ∃ V : Set E, IsOpen V ∧ e Q ∈ V ∧
      ∀ z ∈ K, z.1 ∈ hit (r:=R) V → q ∈ z.2.crossed)
    {z : State R × State r} (lim : z ∈ closure K) (q : N) :
    q ∈ z.2.crossed ↔ e q ∈ z.1.crossed := by
  constructor
  · intro native
    by_contra outside
    have oq : IsOpen (e ⁻¹' z.1.crossedᶜ) := z.1.closed.isOpen_compl.preimage ce
    obtain ⟨a,ma,aq⟩ := mem_closure_iff.mp (Approximating.below_approaches (r:=r) q)
      (e ⁻¹' z.1.crossedᶜ) oq outside
    let T := hit (r:=r) {v | r a v}
    have ot : IsOpen T := isOpen_hit (OpenUpper.above_open a)
    obtain ⟨y,hy,physical⟩ := mem_closure_iff.mp lim ((miss (r:=R) (e a)) ×ˢ T)
      ((isOpen_miss _).prod ot) ⟨ma,⟨q,aq,native⟩⟩
    obtain ⟨p,hp,cross⟩ := hy.2
    exact hy.1 (pointwise y physical a (y.2.lower hp cross))
  · intro extCross
    by_contra nativeMiss
    obtain ⟨a,_,aq,missed⟩ := dense_miss_predecessor dense_univ nativeMiss
    obtain ⟨V,op,eq,forces⟩ := guard a q aq
    obtain ⟨y,hy,physical⟩ := mem_closure_iff.mp lim (hit (r:=R) V ×ˢ miss (r:=r) a)
      ((isOpen_hit op).prod (isOpen_miss a)) ⟨⟨e q,eq,extCross⟩,missed⟩
    exact hy.2 (forces y physical hy.1)

theorem physical_restriction_unique (e : N → E) (ce : Continuous e) (K : Set (State R × State r))
    (pointwise : ∀ z ∈ K, ∀ q, q ∈ z.2.crossed → e q ∈ z.1.crossed)
    (guard : ∀ q Q, r q Q → ∃ V : Set E, IsOpen V ∧ e Q ∈ V ∧
      ∀ z ∈ K, z.1 ∈ hit (r:=R) V → q ∈ z.2.crossed)
    {s : State R} {a b : State r} (ha : (s,a) ∈ closure K) (hb : (s,b) ∈ closure K) :
    a = b := by
  apply State.ext_crossed
  ext q
  exact (closure_physical_reads e ce K pointwise guard ha q).trans
    (closure_physical_reads e ce K pointwise guard hb q).symm
#print axioms closure_physical_reads
#print axioms physical_restriction_unique
end KiwiLean.R404.GPSHereditary
