import KiwiLean.S0005.Axis
import KiwiLean.S0005.ScalarAngle
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Continuous angular tests on the scalar segment

The interval of possible observed coordinates has length two. Therefore
the integer-frequency exponential of its coordinate separates points.
This lets us approximate arbitrary continuous tests of that coordinate. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set Fold Filter Topology
set_option autoImplicit false

def character (k : ℤ) : C(Segment,ℂ) := ⟨fun x => wave k x, by unfold wave; fun_prop⟩

@[simp] theorem character_zero : character 0 = 1 := by ext x : 1; simp [character]
@[simp] theorem character_star (k : ℤ) : star (character k) = character (-k) := by
  ext x : 1
  simp [character,wave_neg]
theorem character_add (k l : ℤ) : character (k+l) = character k * character l := by
  ext x : 1
  simp [character,wave_add]

theorem wave_inj : InjOn (wave 1) (Icc (-1:ℝ) 1) := by
  intro x hx y hy e
  apply Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three] : (1:ℝ) - (-1) < 2*Real.pi) hx hy
  apply Subtype.ext
  simpa [Circle.coe_exp,wave] using e

private def translates (P : C(Segment,ℂ) → Prop) (f : C(Segment,ℂ)) :=
  ∀ k, P (f * character k)

private theorem translates_add {P : C(Segment,ℂ) → Prop}
    (add : ∀ f g, P f → P g → P (f+g)) {f g : C(Segment,ℂ)}
    (a : translates P f) (b : translates P g) : translates P (f+g) := by
  intro k
  rw [add_mul]
  exact add _ _ (a k) (b k)

private theorem generated {P : C(Segment,ℂ) → Prop}
    (add : ∀ f g, P f → P g → P (f+g))
    (mul : ∀ (c : ℂ) f, P f → P (c • f))
    {u : C(Segment,ℂ)}
    (h : u ∈ StarAlgebra.adjoin ℂ ({character 1} : Set C(Segment,ℂ))) :
    ∀ f, translates P f → translates P (u*f) ∧ translates P (star u*f) := by
  induction h using StarAlgebra.adjoin_induction with
  | mem u hu =>
    obtain rfl : u = character 1 := hu
    intro f hf
    rw [character_star]
    have a (k : ℤ) : translates P (character k*f) := by
      intro j
      rw [mul_comm _ f,mul_assoc,← character_add]
      exact hf _
    exact ⟨a _,a _⟩
  | algebraMap c =>
    intro f hf
    constructor
    · intro k
      rw [mul_assoc,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      exact mul c _ (hf k)
    intro k
    rw [mul_assoc,Algebra.algebraMap_eq_smul_one,star_smul,star_one,smul_mul_assoc,one_mul]
    exact mul _ _ (hf k)
  | add x y _ _ l r =>
    intro f hf
    rw [add_mul,star_add,add_mul]
    exact ⟨translates_add add (l f hf).1 (r f hf).1, translates_add add (l f hf).2 (r f hf).2⟩
  | mul x y _ _ l r =>
    intro f h
    rw [mul_assoc,star_mul,mul_assoc]
    exact ⟨(l _ (r f h).1).1,(r _ (l f h).2).2⟩
  | star x _ ih =>
    intro f h
    rw [star_star]
    exact (ih f h).symm

theorem character_dense {P : C(Segment,ℂ) → Prop}
    (base : ∀ k, P (character k))
    (add : ∀ f g, P f → P g → P (f+g))
    (mul : ∀ (c : ℂ) f, P f → P (c • f))
    (lim : ∀ (f : ℕ → C(Segment,ℂ)) g, (∀ n, P (f n)) → Tendsto f atTop (𝓝 g) → P g)
    (g : C(Segment,ℂ)) : P g := by
  let A := StarAlgebra.adjoin ℂ ({character 1} : Set C(Segment,ℂ))
  have sep : A.SeparatesPoints := by
    intro x y ne
    use character 1
    exact ⟨⟨character 1,StarAlgebra.subset_adjoin _ _ (Set.mem_singleton _),rfl⟩,
      fun e => ne (Subtype.ext (wave_inj x.property y.property e))⟩
  have h : g ∈ A.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    exact StarSubalgebra.mem_top
  rw [← SetLike.mem_coe,StarSubalgebra.topologicalClosure_coe] at h
  obtain ⟨f,hf,t⟩ := mem_closure_iff_seq_limit.mp h
  apply lim f g _ t
  intro n
  have one : translates P 1 := by intro k; rw [one_mul]; exact base k
  simpa using (generated add mul (hf n) 1 one).1 0

#print axioms character_dense
end KiwiLean.S0005.Axis
