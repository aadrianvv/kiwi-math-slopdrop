import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

/-! A polygonal path between two ordinary chambers can be chosen to avoid
every intersection of distinct walls, with its intermediate point in any
given nonempty open set. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Filter Topology Set
set_option autoImplicit false
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

theorem generic_dual_in_open (f : I → Dual ℝ E)
    (nz : ∀ i, ∃ v, f i v ≠ 0) {U : Set E} (op : IsOpen U) {c : E} (hc : c ∈ U) :
    ∃ x ∈ U, ∀ i, f i x ≠ 0 := by
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f nz
  have cont : Continuous (fun t : ℝ => c+t • v) := by fun_prop
  have close : ∀ᶠ t : ℝ in 𝓝[≠] 0, c+t • v ∈ U := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, c+t • v∈U :=
      cont.continuousAt.eventually (op.mem_nhds (by simpa using hc))
    exact h.filter_mono nhdsWithin_le_nhds
  have valid (i : I) : ∀ᶠ t : ℝ in 𝓝[≠] 0, f i (c+t • v) ≠ 0 := by
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases h : f i c = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h,zero_add]
      exact mul_ne_zero ht (hv i)
    · have hcont : Continuous (fun t : ℝ => f i c+t*f i v) := by fun_prop
      have e : ∀ᶠ t : ℝ in 𝓝 0, f i c+t*f i v ≠ 0 :=
        hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
      exact e.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,good⟩ := (close.and (Filter.eventually_all.mpr valid)).exists
  exact ⟨c+t • v,ht,good⟩

def crossDet (f g : Dual ℝ E) (a : E) : Dual ℝ E :=
  f a • g - g a • f

theorem crossDet_eval (f g : Dual ℝ E) (a c : E) :
    crossDet f g a c = f a*g c - g a*f c := rfl

theorem noncollision (f g : Dual ℝ E) (a c : E)
    (ha : f a ≠ 0) (det : crossDet f g a c ≠ 0) (t : ℝ)
    (hf : f ((1-t) • a+t • c) = 0) :
    g ((1-t) • a+t • c) ≠ 0 := by
  intro hg
  by_cases z : t=0
  · subst t
    simp at hf
    exact ha hf
  have eq : t * crossDet f g a c =
      f a*g ((1-t) • a+t • c) - g a*f ((1-t) • a+t • c) := by
    rw [crossDet_eval]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  rw [hf,hg,mul_zero,mul_zero,sub_zero] at eq
  exact (mul_ne_zero z det) eq

theorem generic_two_segments (f : I → Dual ℝ E) (a b : E)
    (ha : ∀ i, f i a ≠ 0) (hb : ∀ i, f i b ≠ 0)
    (distinct : ∀ i j, i≠j → ∃ z, f i z=0 ∧ f j z≠0)
    {U : Set E} (op : IsOpen U) {u : E} (hu : u∈U) :
    ∃ c ∈ U, (∀ i, f i c ≠ 0) ∧
      (∀ i j, i≠j → ∀ t : ℝ,
        f i ((1-t) • a+t • c)=0 → f j ((1-t) • a+t • c)≠0) ∧
      (∀ i j, i≠j → ∀ t : ℝ,
        f i ((1-t) • b+t • c)=0 → f j ((1-t) • b+t • c)≠0) := by
  let P := {p : I × I // p.1≠p.2}
  let g : I ⊕ (P ⊕ P) → Dual ℝ E :=
    Sum.elim f (Sum.elim (fun p : P => crossDet (f p.val.1) (f p.val.2) a)
                            (fun p : P => crossDet (f p.val.1) (f p.val.2) b))
  have dn (x : E) (hx : ∀ i, f i x≠0) (p : P) :
      ∃ z, crossDet (f p.val.1) (f p.val.2) x z ≠ 0 := by
    obtain ⟨z,h,k⟩ := distinct p.val.1 p.val.2 p.property
    refine ⟨z,?_⟩
    rw [crossDet_eval,h,mul_zero,sub_zero]
    exact mul_ne_zero (hx _) k
  have good (i : I ⊕ (P ⊕ P)) : ∃ v, g i v≠0 := by
    rcases i with i|i
    · exact ⟨a,ha i⟩
    rcases i with i|i
    · exact dn a ha i
    exact dn b hb i
  obtain ⟨c,hc,hn⟩ := generic_dual_in_open g good op hu
  refine ⟨c,hc,fun i => hn (Sum.inl i),?_,?_⟩
  · intro i j ne t h
    exact noncollision (f i) (f j) a c (ha i) (hn (Sum.inr (Sum.inl ⟨(i,j),ne⟩))) t h
  · intro i j ne t h
    exact noncollision (f i) (f j) b c (hb i) (hn (Sum.inr (Sum.inr ⟨(i,j),ne⟩))) t h

#print axioms generic_two_segments
end KiwiLean.R420.Wall
