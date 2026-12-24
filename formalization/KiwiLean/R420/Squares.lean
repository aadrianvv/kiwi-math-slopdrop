module

public import KiwiLean.R420.Divide
public import KiwiLean.R420.Symmetry

/-! # Squaring an invisible form in the natural-coordinate proof

Use exchange to descend the family G(c) = F(xc). The result z satisfies
ℓ z = x². In degree k+1 cancellation then gives z c = F(xc). Thus
multiplication by z is represented by F², proving invisibility again. -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V] {d k : ℕ}
    {Δ : P26a.FaceRing.Complex V} {θ : Fin d → V → K}
    {tr : Canonical.Ring Δ θ →ₗ[K] K}
    [FiniteDimensional K (Canonical.Ring Δ θ)]
    {l x : Canonical.Ring Δ θ}
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "v" => vertex Δ θ

variable (soc : Socle (linear Δ θ) d tr) (hd : d = k+2+(k+2))
    (cut : Bounded Δ (k+3)) (hl : l ∈ linear Δ θ) (r : Regular (linear Δ θ ^(k+1)) (l^2))
    (links : Links Δ θ k l)

include soc hd cut hl r links in
theorem square_invisible (hx : x ∈ U) (inv : Invisible U (k+1) l x) :
    ∃ z ∈ U, l*z = x^2 ∧ Invisible U (k+1) l z := by
  obtain ⟨F,f⟩ := action_of_invisible r inv
  have bal {t c : A} (ht : t ∈ U) (hc : c ∈ U^k) : t * F (x*c) = x * F (t*c) :=
    exchange f r hl hx links soc hd ht hc
  let G (c : A) := F (x*c)
  have deg : ∀ c ∈ U^k, G c ∈ U^(k+1) := fun c h => f.degree _ (up hx h)
  have rep (c : A) (hc : c ∈ U^k) : l * G c = x^2 * c := by
    rw [sq,mul_assoc]
    exact f.rep _ (up hx hc)
  have vm (i : V) : v i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  have sym (n : ℕ) (e : k = n+1) (c : A) (hc : c ∈ U^n) (i j : V) :
      v i * G (v j * c) = v j * G (v i * c) := by
    have m (a : V) : v a * c ∈ U^k := by rw [e]; exact up (vm a) hc
    exact (bal (vm i) (m j)).trans ((by rw [mul_left_comm (v i)] :
      x * F (v i * (v j * c)) = x * F (v j * (v i * c))).trans (bal (vm j) (m i)).symm)
  obtain ⟨z,hz,eq⟩ := divide soc cut (by omega) (by omega) hl
    (show x^2 ∈ U^2 by rw [sq U,sq x]; exact Submodule.mul_mem_mul hx hx) G deg rep sym
  have act (c : A) (hc : c ∈ U^k) : z*c = G c := by
    exact congrArg Subtype.val
      (r.cancel (a:=⟨_,up hz hc⟩) (b:=⟨_,deg c hc⟩) (by
        change l * (z*c) = l * G c
        rw [← mul_assoc,eq,rep c hc]))
  refine ⟨z,hz,eq,?_⟩
  intro a ha
  have mul : z*a = x*F a := by
    rw [pow_succ' U] at ha
    refine Submodule.mul_induction_on (C:=fun b => z*b = x*F b) ha ?_ ?_
    · intro t ht c hc
      rw [mul_left_comm,act c hc]
      exact bal ht hc
    · intro a b p q
      rw [map_add,mul_add,mul_add,p,q]
  exact ⟨F (F a),f.degree _ (f.degree _ ha),(f.rep _ (f.degree _ ha)).trans mul.symm⟩

#print axioms square_invisible
end KiwiLean.R420.Natural
