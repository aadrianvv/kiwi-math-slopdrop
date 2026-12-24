module

public import KiwiLean.R420.Duality

/-! # Classes supported on a circuit

Suppose a class is annihilated by all vertices off a circuit of rays.
If any one circuit vertex kills the class as well, interpolation kills
all linear multiples. Below the socle this forces the class to vanish.
Iteration detects every supported class by a single vertex power and
excludes supported classes when a small enough nonface is present. -/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d i : ℕ} {Δ : Complex V} {θ : Fin d → V → ℝ}
    {C : Finset V} {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "X" => vertex Δ θ

@[expose] def Circuit (θ : Fin d → V → ℝ) (C : Finset V) :=
  ∀ v ∈ C, ∀ b : V → ℝ, ∃ t ∈ Submodule.span ℝ (Set.range θ),
    ∀ j ∈ C, j ≠ v → t j = b j

@[expose] def Supported (Δ : Complex V) (θ : Fin d → V → ℝ) (C : Finset V)
    (a : Canonical.Ring Δ θ) := ∀ j ∉ C, vertex Δ θ j * a = 0

variable (soc : Socle (linear Δ θ) d tr) (circ : Circuit θ C) {a : Canonical.Ring Δ θ}

theorem Supported.mul (h : Supported Δ θ C a) (b : A) : Supported Δ θ C (b*a) := by
  intro j hj
  rw [mul_left_comm,h j hj,mul_zero]

include soc circ

theorem peel (hi : i < d) (ha : a ∈ U ^ i) (h : Supported Δ θ C a)
    {v : V} (hv : v ∈ C) (zero : X v * a = 0) : a = 0 := by
  classical
  apply soc.lower _ hi _ ha
  intro u hu
  obtain ⟨b,hb⟩ : ∃ b, Origin.descend Δ θ b = u := by
    rw [← pow_one (linear Δ θ),← component] at hu
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := form_exists hp
    exact ⟨b,rfl⟩
  obtain ⟨t,ht,eq⟩ := circ _ hv b
  rw [← Origin.descend_ker,LinearMap.mem_ker] at ht
  rw [← hb,← sub_zero (Origin.descend Δ θ b),← ht,← map_sub,ht]
  change Canonical.project Δ θ (form (b-t)) * a = 0
  rw [form,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,smul_mul_assoc]
  by_cases hj : j ∈ C
  · by_cases ne : j = v
    · subst j
      exact congrArg ((b-t) v • ·) zero |>.trans (smul_zero _)
    rw [Pi.sub_apply,eq j hj ne,sub_self,zero_smul]
  exact congrArg ((b-t) j • ·) (h _ hj) |>.trans (smul_zero _)

theorem nonface (ha : a ∈ U ^ i) (h : Supported Δ θ C a)
    {s : Finset V} (sub : s ⊆ C) (small : i+s.card ≤ d) (bad : ¬ Δ.face s) : a = 0 := by
  classical
  have zero : square Δ θ s * a = 0 := by rw [nonface_zero bad,zero_mul]
  clear bad
  induction s using Finset.induction_on generalizing a i with
  | empty => simpa [square] using zero
  | @insert v s hv ih =>
    rw [Finset.card_insert_of_notMem hv] at small
    rw [square,Finset.prod_insert hv,mul_assoc,mul_left_comm] at zero
    apply peel soc circ (by omega) ha h (sub (Finset.mem_insert_self _ _))
    have mem : X v ∈ U := Submodule.subset_span (Set.mem_range_self v)
    exact ih (Natural.up mem ha) (h.mul _) ((Finset.subset_insert _ _).trans sub) (by omega) zero

theorem detect {v : V} (hv : v ∈ C) (le : i ≤ d) (ha : a ∈ U ^ i) (h : Supported Δ θ C a)
    (zero : tr ((X v)^(d-i) * a) = 0) : a = 0 := by
  have aux (n : ℕ) {j : ℕ} (size : n+j=d) {b : A} (hb : b ∈ U ^ j)
      (k : Supported Δ θ C b) (eq : tr ((X v)^n * b) = 0) : b = 0 := by
    induction n generalizing b j with
    | zero =>
      rw [pow_zero,one_mul] at eq
      rw [show j=d by omega] at hb
      exact soc.top _ hb eq
    | succ n ih =>
      rw [pow_succ,mul_assoc] at eq
      have mem : X v ∈ U := Submodule.subset_span (Set.mem_range_self v)
      exact peel soc circ (by omega) hb k hv
        (ih (j:=j+1) (by omega) (Natural.up mem hb) (k.mul _) eq)
  exact aux (d-i) (by omega) ha h zero

theorem proportional {v : V} (hv : v ∈ C) (le : i ≤ d) (ha : a ∈ U ^ i)
    (h : Supported Δ θ C a) (ne : a ≠ 0) {b : A} (hb : b ∈ U ^ i)
    (k : Supported Δ θ C b) : ∃ c : ℝ, b = c • a := by
  let t := (X v)^(d-i)
  have nz : tr (t*a) ≠ 0 := fun eq => ne (detect soc circ hv le ha h eq)
  let c := tr (t*b) / tr (t*a)
  refine ⟨c,sub_eq_zero.mp (detect soc circ hv le
    (Submodule.sub_mem _ hb (Submodule.smul_mem _ c ha)) ?_ ?_)⟩
  · intro j out
    rw [mul_sub,mul_smul_comm,k j out,h j out,smul_zero,sub_zero]
  change tr (t * (b-c • a)) = 0
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]

#print axioms nonface
#print axioms proportional
end KiwiLean.R420.Wall
