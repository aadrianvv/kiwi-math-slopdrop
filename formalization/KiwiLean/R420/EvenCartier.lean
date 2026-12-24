module

public import KiwiLean.R420.Parameters
public import KiwiLean.P26a.CartierRows
public import KiwiLean.P26a.LowerSocle

/-! # Middle squares in even dimension in characteristic two

Use the Cartier functional of P26a. Every parameter row is paired
with another row, so no sum-of-variables factor is needed. -/
public section
noncomputable section
namespace KiwiLean.R420.Even
open P26a P26a.FaceRing P26a.FaceRing.Cartier P26a.FaceRing.Stars MvPolynomial
set_option autoImplicit false

variable {V F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K 2]
    {n : ℕ} [Fintype V] {θ : Fin n → V → K}

@[expose] def Directions (F : Type*) [Field F] [Algebra F K] (θ : Fin n → V → K) : Prop :=
  ∀ i v, ∃ d : Derivation F K K, d (θ i v) = 1 ∧
    (∀ w, w ≠ v → d (θ i w) = 0) ∧ (∀ j, j ≠ i → ∀ w, d (θ j w) = 0)

theorem generic_directions (F V : Type*) [Field F] : Directions F (R420.parameters n V F) := by
  intro i v
  let L := FractionRing (MvPolynomial (Fin n × V) F)
  refine ⟨PencilBridge.Fractions.extend L (pderiv (i,v)), ?_, ?_, ?_⟩
  · rw [R420.parameters,PencilBridge.Fractions.extend_apply,pderiv_X_self,map_one]
  · intro w ne
    rw [R420.parameters,PencilBridge.Fractions.extend_apply,pderiv_X_of_ne (by simp [ne]),map_zero]
  · intro j ne w
    rw [R420.parameters,PencilBridge.Fractions.extend_apply,pderiv_X_of_ne (by simp [ne]),map_zero]

theorem pick_all (dirs : Directions F θ) (D : Functional V K) (a : Fin n → V)
    (s : Finset (Fin n)) (p : MvPolynomial V K) (fixed : ∀ d : Derivation F K K, Fixed d p)
    (zero : read D ((∏ i ∈ s, form (θ i)) * p) = 0) :
    read D ((∏ i ∈ s, X (a i)) * p) = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simpa only [Finset.prod_empty] using zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_comm (X _),mul_assoc]
    apply ih (X (a i) * p) (fun d => (fixed_X d _).mul (fixed d))
    obtain ⟨d,hv,hz,other⟩ := dirs i (a i)
    have prod : Fixed d (∏ j ∈ s, form (θ j)) :=
      fixed_prod fun j hj => fixed_form (other j (fun e => hi (e ▸ hj)))
    rw [Finset.prod_insert hi,mul_assoc] at zero
    rw [← mul_assoc,mul_comm _ (X _),mul_assoc,
      ← pick (constant_read d D) (prod.mul (fixed d)) hv hz,zero,map_zero]


theorem paired {s : ℕ} {θ : Fin (s+s) → V → K} (dirs : Directions F θ)
    {Δ : P26a.FaceRing.Complex V} {q : MvPolynomial V K}
    (mem : q^2 ∈ Δ.reduced θ) (a : Fin s → V) :
    (∏ i, X (a i)) * q ∈ Δ.reduced θ := by
  by_contra bad
  obtain ⟨D,ne,ker⟩ := Submodule.exists_le_ker_of_notMem
    (K := K) (p := (Δ.reduced θ).restrictScalars K) bad
  have zero := read_reduced D (Δ := Δ) (θ := θ)
    (fun p hp => LinearMap.mem_ker.mp (ker hp)) mem
  have picked := pick_all dirs D (Fin.append a a) Finset.univ _
    (fun d => fixed_square d q) zero
  rw [Fin.prod_univ_add] at picked
  simp only [Fin.append_left,Fin.append_right] at picked
  rw [← sq,← mul_pow,read_square] at picked
  exact ne (sq_eq_zero_iff.mp picked)

omit [CharP K 2] in
theorem strip {Δ : P26a.FaceRing.Complex V} [DecidableEq V] [HomologyField K]
    (h : Complex.HomologySphere n Δ) (piv : Pivots Δ θ)
    {k m : ℕ} (eq : k+m = n) {q : MvPolynomial V K} (hom : q.IsHomogeneous k)
    (ann : ∀ a : Fin m → V, (∏ i, X (a i)) * q ∈ Δ.reduced θ) :
    q ∈ Δ.reduced θ := by
  induction m generalizing k q with
  | zero => simpa using ann Fin.elim0
  | succ m ih =>
    apply no_socle h piv (by omega) hom
    intro v
    apply ih (by omega) ((isHomogeneous_X K v).mul hom)
    intro a
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_comm (X v),
      mul_assoc] using ann (Fin.cons v a)

theorem mod_two {Δ : P26a.FaceRing.Complex V} [DecidableEq V] {s : ℕ}
    (h : Complex.HomologySphere n Δ) (hd : n = s+s)
    {q : MvPolynomial V (Functions n V (ZMod 2))} (hom : q.IsHomogeneous s)
    (mem : q^2 ∈ Δ.reduced (R420.parameters n V (ZMod 2))) :
    q ∈ Δ.reduced (R420.parameters n V (ZMod 2)) := by
  subst n
  let _ : HomologyField (Functions (s+s) V (ZMod 2)) := ⟨Or.inr inferInstance⟩
  exact strip h (R420.generic_pivots (ZMod 2) h) rfl hom
    (paired (generic_directions _ _) mem)

#print axioms mod_two
end KiwiLean.R420.Even
