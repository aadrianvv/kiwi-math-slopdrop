module

public import KiwiLean.R420.Descent

public section

/-! # The obstruction on an odd-dimensional section

Suppose multiplication by l from degree k to degree k+1 were onto.
Each linear form would act there by a multiplier. Injectivity of l²
makes all the multipliers commute. The exchange identity then holds
without any parameter variation. Degree descent makes every linear
form proportional to l, which forces a forbidden missing face.
-/
noncomputable section
namespace KiwiLean.R420.Section
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {d k : ℕ} {l : A} {tr : A →ₗ[K] K}

private theorem commuting {x y : A} {E : Submodule K A}
    (reg : Regular E (l^2)) {F G : End K E}
    (f : Represents E l x F) (g : Represents E l y G) (a : E) :
    G (F a) = F (G a) := by
  apply sub_eq_zero.mp
  apply reg
  rw [Submodule.coe_sub,mul_sub,sq,mul_assoc,mul_assoc,g,f,
    mul_left_comm l y,mul_left_comm l x,f,g,mul_left_comm x y,sub_self]

theorem exchange (soc : Socle U d tr) (hd : k+k < d)
    (reg : Regular (U ^ k) (l^2))
    (all : ∀ x ∈ U, Invisible U k l x)
    {x : A} {F : End K ↥(U ^ k : Submodule K A)} (f : Represents (U^k) l x F) (a b) :
    (F a : A) * (b : ↥(U ^ k : Submodule K A)) = (a:A) * F b := by
  apply sub_eq_zero.mp
  apply soc.lower (k+k) hd
  · rw [pow_add]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (F a).property b.property)
      (Submodule.mul_mem_mul a.property (F b).property)
  intro y hy
  obtain ⟨G,g⟩ := (all _ hy).represents reg
  rw [mul_sub,← mul_assoc,← g,commuting reg f g,f,sub_eq_zero]
  calc
    _ = (G a : A) * (x * (b:A)) := by ac_rfl
    _ = (G a : A) * (l * (F b:A)) := by rw [f]
    _ = (l * (G a:A)) * (F b:A) := by ac_rfl
    _ = _ := by rw [g,mul_assoc]

private theorem powers_nonzero [Nontrivial A] (soc : Socle U d tr) (hl : l ∈ U)
    (rank : ∀ x ∈ U, ∃ c : K, x = c • l) (n : ℕ) (hn : n ≤ d) : l^n ≠ 0 := by
  induction n with
  | zero => rw [pow_zero]; exact one_ne_zero
  | succ n ih =>
    intro h
    apply ih (by omega)
    apply soc.lower n (by omega) _ (U.pow_mem_pow hl n)
    intro x hx
    obtain ⟨c,rfl⟩ := rank _ hx
    rw [smul_mul_assoc,← pow_succ',h,smul_zero]

variable [Fintype V] {Δ : Complex V} {θ : Fin d → V → K}
    {trace : Canonical.Ring Δ θ →ₗ[K] K}
local notation "R" => Canonical.Ring Δ θ
local notation "T" => linear Δ θ
local notation "X" => vertex Δ θ

theorem not_rank_one (interp : Interpolates Δ θ) (soc : Socle T d trace)
    (hd : 0 < d) (cut : Bounded Δ d) {b : R} (hb : b ∈ T)
    (rank : ∀ x ∈ T, ∃ c : K, x = c • b) : False := by
  classical
  let _ := Canonical.nontrivial Δ θ
  have nz := powers_nonzero soc hb rank
  have bn : b ≠ 0 := by simpa using nz 1 hd
  choose c eq using fun i => rank (X i) (Submodule.subset_span (Set.mem_range_self i))
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have face : Δ.face s := by
    by_contra nf
    obtain ⟨t,sub,missing⟩ := Δ.minimal nf
    have ct : ∏ i ∈ t, c i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp (sub hi)).2
    have z := nonface_zero (θ:=θ) missing.1
    simp only [square,eq,Finset.prod_smul,Finset.prod_const] at z
    exact (smul_ne_zero ct (nz t.card (cut t missing))) z
  have all_zero (i : V) : X i = 0 := by
    obtain ⟨a,ha,rel⟩ := relation interp face (fun j => if j = i then 1 else 0)
    by_cases ci : c i = 0
    · rw [eq,ci,zero_smul]
    have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,ci⟩
    rw [Finset.sum_eq_single i,ha i hi,ite_eq_left rfl,one_smul] at rel
    · exact rel
    · intro j _ ne
      by_cases cj : c j = 0
      · rw [eq,cj,zero_smul,smul_zero]
      rw [ha j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cj⟩),ite_eq_right ne,zero_smul]
    · simp
  apply bn
  apply (show T ≤ ⊥ from Submodule.span_le.mpr ?_) hb
  rintro _ ⟨i,rfl⟩
  exact all_zero i

theorem gap [CharZero K] (interp : Interpolates Δ θ) (soc : Socle T d trace)
    (hd : d = k+1+(k+2)) (cut : Bounded Δ (k+3)) {b : R} (hb : b ∈ T)
    (reg : Regular (T^k) (b^2)) (all : ∀ x ∈ T, Invisible T k b x) : False := by
  let _ := Canonical.finite interp
  apply not_rank_one interp soc (by omega) (fun s e => (cut s e).trans (by omega)) hb
  intro x hx
  obtain ⟨F,f⟩ := (all x hx).represents reg
  obtain ⟨c,hc⟩ := descent soc cut (k:=k) (by omega) (by omega)
    (fun a => (F a:R)) (fun a => (F a).property) (exchange soc (by omega) reg all f)
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply soc.strip (j:=k) (i:=1) (by omega)
  · rw [pow_one]
    exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hb)
  intro a ha
  let z : ↥(T ^ k : Submodule K R) := ⟨a,ha⟩
  change (x - c • b) * (z:R) = 0
  rw [sub_mul,← f,hc,mul_smul_comm,smul_mul_assoc,sub_self]

#print axioms gap
end KiwiLean.R420.Section
