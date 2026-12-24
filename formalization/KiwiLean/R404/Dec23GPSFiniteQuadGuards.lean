import KiwiLean.R404.Dec23GPSHereditaryMetric

/-! No boundary-null or preassigned continuum hypothesis. In the compact
hereditary state space, finite *guarded pairs* of fixed quads detect
macroscopic state disagreement. The pairs can all be taken from any one
dense set; their actual margins are kept in the statement. -/
noncomputable section
open Set TopologicalSpace
namespace KiwiLean.R404.GPSHereditary
variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop} [Approximating r]

def Guard (r : X → X → Prop) (d : Set X) := {p : X × X // p.1 ∈ d ∧ p.2 ∈ d ∧ r p.1 p.2}
def alarm {d : Set X} (g : Guard r d) (a b : State r) : Prop :=
  g.val.2 ∈ a.crossed ∧ g.val.1 ∉ b.crossed

def guardOpen {d : Set X} (g : Guard r d) : Set (State r × State r) :=
  (hit {w | r g.val.2 w} ×ˢ miss g.val.1) ∪ (miss g.val.1 ×ˢ hit {w | r g.val.2 w})

theorem isOpen_guardOpen {d : Set X} (g : Guard r d) : IsOpen (guardOpen g) := by
  have H := isOpen_hit (r:=r) (OpenUpper.above_open (r:=r) g.val.2)
  exact (H.prod (isOpen_miss _)).union ((isOpen_miss _).prod H)

omit [Approximating r] in
theorem guardOpen_alarm {d : Set X} {g : Guard r d} {a b : State r} (h : (a,b) ∈ guardOpen g) :
    alarm g a b ∨ alarm g b a := by
  rcases h with ⟨⟨w,rg,wx⟩,missed⟩ | ⟨missed,⟨w,rg,wx⟩⟩
  · exact Or.inl ⟨a.lower rg wx,missed⟩
  · exact Or.inr ⟨b.lower rg wx,missed⟩

private theorem guard_of_diff {d : Set X} (hd : Dense d) {a b : State r} {x : X}
    (hx : x ∈ a.crossed) (missed : x ∉ b.crossed) :
    ∃ g : Guard r d, (a,b) ∈ hit {w | r g.val.2 w} ×ˢ miss g.val.1 := by
  obtain ⟨z,zd,zrx,zn⟩ := dense_miss_predecessor hd missed
  obtain ⟨y,yd,yrz,yn⟩ := dense_miss_predecessor hd zn
  exact ⟨⟨(y,z),yd,zd,yrz⟩,⟨x,zrx,hx⟩,yn⟩

/-- All state pairs outside an arbitrary open neighborhood of the diagonal
trigger one of finitely many strictly nested, genuinely separated crossing
comparisons. The chosen tests do not depend on the states or mesh. -/
theorem finite_guard_pairs {d : Set X} (hd : Dense d) {U : Set (State r × State r)} (ho : IsOpen U)
    (diag : ∀ a : State r, (a,a) ∈ U) :
    ∃ G : Finset (Guard r d), ∀ a b : State r, (a,b) ∉ U →
      ∃ g ∈ G, alarm g a b ∨ alarm g b a := by
  have cover : Uᶜ ⊆ ⋃ g : Guard r d, guardOpen g := by
    rintro ⟨a,b⟩ outside
    have ne : a ≠ b := by rintro rfl; exact outside (diag _)
    by_cases sub : a.crossed ⊆ b.crossed
    · have hnot : ¬ b.crossed ⊆ a.crossed := fun rev => ne (State.ext_crossed (sub.antisymm rev))
      obtain ⟨x,yes,no⟩ := not_subset.mp hnot
      obtain ⟨g,found,mis⟩ := guard_of_diff hd yes no
      exact mem_iUnion.mpr ⟨g,Or.inr ⟨mis,found⟩⟩
    · obtain ⟨x,yes,no⟩ := not_subset.mp sub
      obtain ⟨g,hg⟩ := guard_of_diff hd yes no
      exact mem_iUnion.mpr ⟨g,Or.inl hg⟩
  obtain ⟨G,sub⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover _ isOpen_guardOpen cover
  refine ⟨G,fun a b outside => ?_⟩
  obtain ⟨g,hg,seen⟩ := mem_iUnion₂.mp (sub outside)
  exact ⟨g,hg,guardOpen_alarm seen⟩

/-- Agreement of a finite collection of literal crossing bits forces
uniform closeness of any two states. No continuity of the individual
indicator (a generally false assertion) is used. -/
theorem finite_reads_control {d : Set X} (hd : Dense d) {U : Set (State r × State r)} (ho : IsOpen U)
    (diag : ∀ a : State r, (a,a) ∈ U) :
    ∃ Q : Finset X, (∀ x ∈ Q, x ∈ d) ∧ ∀ a b : State r,
      (∀ x ∈ Q, x ∈ a.crossed ↔ x ∈ b.crossed) → (a,b) ∈ U := by
  classical
  obtain ⟨G,test⟩ := finite_guard_pairs hd ho diag
  refine ⟨G.image (fun g => g.val.2),?_,?_⟩
  · intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    exact g.property.2.1
  · intro a b agree
    by_contra outside
    obtain ⟨g,mem,alarm'⟩ := test a b outside
    have eq := agree g.val.2 (Finset.mem_image_of_mem _ mem)
    rcases alarm' with ⟨hb,hn⟩ | ⟨ha,hn⟩
    · exact hn (b.lower g.property.2.2 (eq.mp hb))
    · exact hn (a.lower g.property.2.2 (eq.mpr ha))

#print axioms finite_guard_pairs
#print axioms finite_reads_control
end KiwiLean.R404.GPSHereditary
