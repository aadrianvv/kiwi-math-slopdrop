module

public import KiwiLean.R420.Prolong

public section

/-! # Iterated degree descent

A balanced map in degree k+1 induces a balanced map in degree k by
prolonging its values on all vertex multiples. Iteration terminates
at degree zero, where any balanced map is multiplication by a scalar.
-/
noncomputable section
namespace KiwiLean.R420
open Module MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [Fintype V] {Δ : Complex V} {d k r : ℕ}
    {θ : Fin d → V → K} {tr : Canonical.Ring Δ θ →ₗ[K] K}

variable (soc : Socle (linear Δ θ) d tr)

local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "v" => vertex Δ θ

private theorem vmul {a : A} (i : V) (ha : a ∈ U ^ k) : v i * a ∈ U ^ (k+1) := by
  rw [pow_succ' U k]
  exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self i)) ha

private def up (i : V) (a : ↥(U ^ k : Submodule K A)) : ↥(U ^ (k+1) : Submodule K A) :=
  ⟨v i * a,vmul _ a.property⟩

include soc in
private theorem vcancel (hk : k < d) {x y : A} (hx : x ∈ U ^ k) (hy : y ∈ U ^ k)
    (test : ∀ i, v i * x = v i * y) : x = y := by
  apply sub_eq_zero.mp
  apply soc.lower _ hk _ (Submodule.sub_mem _ hx hy)
  exact on_vertices fun i => by rw [mul_sub,test,sub_self]

include soc in
private theorem interchange (hk : k+1+(k+1) < d)
    (F : ↥(U ^ (k+1) : Submodule K A) → A) (deg : ∀ a, F a ∈ U ^ (k+1))
    (swap : ∀ a b : ↥(U ^ (k+1) : Submodule K A), F a * (b:A) = (a:A) * F b)
    (a : ↥(U ^ k : Submodule K A)) (i j : V) :
    v i * F (up j a) = v j * F (up i a) := by
  apply sub_eq_zero.mp
  apply soc.strip (j:=k+1) (i:=k+2) (by omega)
  · exact Submodule.sub_mem _ (vmul i (deg _)) (vmul j (deg _))
  intro b hb
  let c : ↥(U ^ (k+1) : Submodule K A) := ⟨b,hb⟩
  change _ * (c:A) = 0
  rw [sub_mul,mul_assoc,mul_assoc,swap,swap,sub_eq_zero]
  change v i * ((v j * (a:A)) * F c) = v j * ((v i * (a:A)) * F c)
  ac_rfl

include soc in
private theorem lower_swap (hk : k+1+(k+1) < d)
    (F : ↥(U ^ (k+1) : Submodule K A) → A)
    (swap : ∀ a b : ↥(U ^ (k+1) : Submodule K A), F a * (b:A) = (a:A) * F b)
    (G : ↥(U ^ k : Submodule K A) → A) (deg : ∀ a, G a ∈ U ^ k)
    (step : ∀ a i, F (up i a) = v i * G a) (a b : ↥(U ^ k : Submodule K A)) : G a * (b:A) = (a:A) * G b := by
  refine vcancel soc (k:=k+k) (by omega) ?_ ?_ fun i => ?_
  · rw [pow_add U]
    exact Submodule.mul_mem_mul (deg a) b.property
  · rw [pow_add U]
    exact Submodule.mul_mem_mul a.property (deg b)
  refine vcancel soc (k:=k+k+1) (by omega) ?_ ?_ fun j => ?_
  · exact vmul i (by rw [pow_add U]; exact Submodule.mul_mem_mul (deg a) b.property)
  · exact vmul i (by rw [pow_add U]; exact Submodule.mul_mem_mul a.property (deg b))
  have g := swap (up i a) (up j b)
  rw [step,step] at g
  change v i * G a * (v j * (b:A)) = v i * (a:A) * (v j * G b) at g
  exact (show _ = v i * G a * (v j * (b:A)) by ac_rfl).trans (g.trans (by ac_rfl))

include soc in
theorem descent [CharZero K] [FiniteDimensional K A] (cut : Bounded Δ r)
    (bound : k+r ≤ d) (hk : k+k < d)
    (F : ↥(U ^ k : Submodule K A) → A) (deg : ∀ a, F a ∈ U ^ k)
    (swap : ∀ a b : ↥(U ^ k : Submodule K A), F a * (b:A) = (a:A) * F b) :
    ∃ c : K, ∀ a, F a = c • (a:A) := by
  induction k with
  | zero =>
    let e : ↥(U ^ 0 : Submodule K A) :=
      ⟨1,by rw [pow_zero U]; exact Submodule.one_le.mp le_rfl⟩
    have mem := deg e
    rw [pow_zero U,Submodule.one_eq_span,Submodule.mem_span_singleton] at mem
    obtain ⟨c,hc⟩ := mem
    refine ⟨c,fun a => ?_⟩
    have z := swap a e
    change F a * 1 = _ at z
    rwa [mul_one,← hc,mul_smul_comm,mul_one] at z
  | succ k ih =>
    have step (a : ↥(U ^ k : Submodule K A)) : ∃ t ∈ U ^ k, ∀ i, F (up i a) = v i * t :=
      prolong soc (fun i => F (up i a)) (fun _ => deg _) (interchange soc hk F deg swap a)
        cut (by omega) (by omega)
    choose G good rel using step
    obtain ⟨c,hc⟩ := ih (by omega) (by omega) G good (lower_swap soc hk F swap G good rel)
    refine ⟨c,fun a => sub_eq_zero.mp ?_⟩
    apply soc.strip (j:=k) (i:=k+1) (by omega)
    · exact Submodule.sub_mem _ (deg a) (Submodule.smul_mem _ c a.property)
    intro b hb
    apply soc.lower (k+1+k) (by omega)
    · rw [pow_add U]
      exact Submodule.mul_mem_mul (Submodule.sub_mem _ (deg a)
        (Submodule.smul_mem _ c a.property)) hb
    apply on_vertices
    intro i
    let z : ↥(U ^ k : Submodule K A) := ⟨b,hb⟩
    have g := swap a (up i z)
    rw [rel,hc] at g
    change F a * (v i * b) = (a:A) * (v i * (c • b)) at g
    rw [mul_left_comm,sub_mul,g,mul_smul_comm,mul_smul_comm,smul_mul_assoc,sub_self]

#print axioms descent
end KiwiLean.R420
