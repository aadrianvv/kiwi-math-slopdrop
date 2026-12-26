import KiwiLean.S0009.CoinStop

/-! First passage at an arbitrary integer, with exact decomposition
at each intermediate level. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def pass (z : ℤ) : Set Word :=
  {w | tip w = z ∧ ∀ u v : Word, u++v=w → tip u = z → v=[]}

lemma pass_stop (z : ℤ) : Stop (pass z) := fun u v hu hv => hv.2 u v rfl hu.1

@[simp] lemma pass_zero : pass 0 = {[]} :=
  stop_empty (pass_stop _) ⟨rfl,fun _ _ h _ => (List.append_eq_nil_iff.mp h).2⟩

lemma pass_split {w : Word} {z : ℤ} (e : tip w = z) :
    ∃ u ∈ pass z, ∃ v, u++v=w := by
  by_cases q : ∀ u v : Word, u++v=w → tip u=z → v=[]
  · exact ⟨w,⟨e,q⟩,[],by simp⟩
  push Not at q
  obtain ⟨u,v,rfl,h,g⟩ := q
  have K : u.length < (u++v).length := by simp [List.length_pos_iff.mpr g]
  obtain ⟨a,ha,b,rfl⟩ := pass_split h
  exact ⟨a,ha,b++v,by simp⟩
termination_by w.length

lemma crosses {w : Word} {z : ℤ} (p : (0 ≤ z ∧ z ≤ tip w) ∨ (tip w ≤ z ∧ z ≤ 0)) :
    ∃ u ∈ pass z, ∃ v, u++v=w := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [tip_nil] at p
    exact pass_split (by rw [tip_nil];omega)
  | append_singleton w b ih =>
    by_cases q : tip (w++[b]) = z
    · exact pass_split q
    have d : step b = 1 ∨ step b = -1 := by cases b <;> simp [step]
    simp only [tip_append,tip_cons,tip_nil,add_zero] at p q
    obtain ⟨u,hu,v,rfl⟩ := ih (by omega)
    exact ⟨u,hu,v++[b],by simp⟩

lemma pass_add {a b : ℤ} (p : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    pass (a+b) = join (pass a) (pass b) := by
  ext w
  constructor
  · intro h
    obtain ⟨u,hu,v,rfl⟩ := crosses (w := w) (z := a) (by rw [h.1];omega)
    have E := h.1
    rw [tip_append,hu.1] at E
    refine ⟨u,hu,v,⟨by omega,?_⟩,rfl⟩
    rintro r s rfl g
    exact h.2 (u++r) s (by simp) (by rw [tip_append,hu.1,g])
  rintro ⟨u,hu,v,hv,rfl⟩
  refine ⟨by rw [tip_append,hu.1,hv.1],?_⟩
  intro r s e g
  obtain ⟨t,ht,q,rfl⟩ := crosses (w := r) (z := a) (by rw [g];omega)
  rw [List.append_assoc] at e
  have E := (pass_stop a).unique ht hu e
  subst t
  have Q := List.append_cancel_left e
  rw [tip_append,hu.1] at g
  exact hv.2 q s Q (by omega)

lemma pass_cons {a : ℤ} (e : a ≠ 0) (b : Bool) :
    branch (pass a) b = pass (a-step b) := by
  ext w
  constructor
  · intro p
    have P := p.1
    rw [tip_cons] at P
    refine ⟨by omega,?_⟩
    rintro u v rfl h
    exact p.2 (b::u) v rfl (by rw [tip_cons,h];omega)
  intro p
  refine ⟨by rw [tip_cons,p.1];omega,?_⟩
  rintro (_|⟨a,u⟩) v f h
  · exact (e h.symm).elim
  obtain ⟨rfl,rfl⟩ := List.cons.inj f
  rw [tip_cons] at h
  exact p.2 u v rfl (by omega)

theorem pass_tick {a : ℤ} (e : a ≠ 0) : pass a = Tick {a} 1 := by
  ext w
  constructor
  · intro h
    have q : w ≠ [] := by intro r; exact e (h.1.symm.trans (by simp [r]))
    obtain ⟨u,k,v,rfl⟩ := tick_split (arrivals_last (S := {a}) q h.1)
    have up : u ≠ [] := by
      intro r
      have := k.1
      simp [r] at this
    have E : v = [] := h.2 _ _ rfl (k.2.resolve_left up)
    simpa only [E,List.append_nil] using k
  intro h
  have ne : w ≠ [] := by
    intro r
    have := h.1
    simp [r] at this
  refine ⟨h.2.resolve_left ne,?_⟩
  rintro u v rfl g
  have m := arrivals_last (S := {a}) (w := u)
    (by intro r;exact e (g.symm.trans (by simp [r]))) g
  obtain ⟨s,hs,t,rfl⟩ := tick_split m
  have H := (tick_stop _ _ s (t++v) hs (by rw [←List.append_assoc];exact h))
  exact (List.append_eq_nil_iff.mp H).2

end KiwiLean.S0009
