module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeEval
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped MonoidAlgebra
variable {G H K : Type*} [CommGroup G] [CommGroup H] [Field K]

noncomputable def latticeExtend (e : G →* H) (f : G → ℚ) (x : H) : ℚ := by
  classical
  exact if hx : ∃ g, e g=x then f (Classical.choose hx) else 0

theorem latticeExtend_image (e : G →* H) (he : Function.Injective e) (f : G → ℚ) (g : G) :
    latticeExtend e f (e g) = f g := by
  unfold latticeExtend
  rw [dite_eq_left ⟨g,rfl⟩]
  congr 1
  apply he
  exact Classical.choose_spec (p := fun c => e c = e g) ⟨g,rfl⟩

theorem latticeExtend_out (e : G →* H) (f : G → ℚ) {h : H} (hh : ¬∃ g, e g=h) :
    latticeExtend e f h = 0 := by
  simp [latticeExtend,hh]

theorem latticeExtend_ext (e : G →* H) {p q : H → ℚ}
    (hi : ∀ g, p (e g) = q (e g)) (ho : ∀ h, (¬∃ g, e g=h) → p h=0 ∧ q h=0) :
    p=q := by
  funext h
  by_cases H : ∃ g, e g=h
  · obtain ⟨g,rfl⟩ := H
    exact hi g
  · exact (ho _ H).1.trans (ho _ H).2.symm

theorem latticeExtend_shift (e : G →* H) (he : Function.Injective e)
    (d : ℚ[G]) (f : G → ℚ) :
    MonoidAlgebra.mapDomainRingHom ℚ e d • latticeExtend e f = latticeExtend e (d • f) := by
  induction d using MonoidAlgebra.induction_linear with
  | zero =>
    apply latticeExtend_ext e
    · intro z; simp [latticeExtend_image e he]
    · intro z hz; simp [latticeExtend_out e _ hz]
  | add a b ha hb =>
    rw [map_add,add_smul,add_smul,ha,hb]
    apply latticeExtend_ext e
    · intro z; simp [latticeExtend_image e he]
    · intro z hz; simp [latticeExtend_out e _ hz]
  | single a r =>
    change MonoidAlgebra.mapDomain e (MonoidAlgebra.single a r) • _ = _
    rw [MonoidAlgebra.mapDomain_single]
    apply latticeExtend_ext e
    · intro z
      rw [single_smul_apply, ←map_inv, ←map_mul, latticeExtend_image e he,
        latticeExtend_image e he, single_smul_apply]
    · intro z hz
      have hh : ¬∃ g, e g = (e a)⁻¹*z := by
        rintro ⟨g,hg⟩
        apply hz
        exact ⟨a*g, by rw [map_mul,hg,mul_inv_cancel_left]⟩
      simp [single_smul_apply,latticeExtend_out e _ hz,latticeExtend_out e _ hh]

theorem latticeExtend_delta (e : G →* H) (he : Function.Injective e) :
    latticeExtend e deltaOne = deltaOne := by
  apply latticeExtend_ext e
  · intro g
    rw [latticeExtend_image e he]
    have heq : e g=1 ↔ g=1 := ⟨fun h => he (h.trans (map_one e).symm), fun h => h ▸ map_one e⟩
    unfold deltaOne
    by_cases h : g=1 <;> simp [h,heq]
  · intro h hh
    have H : h ≠ 1 := fun h1 => hh ⟨1,by simp [h1]⟩
    simp [latticeExtend_out e _ hh,deltaOne,H]

theorem latticeExtend_eta (e : G →* H) (he : Function.Injective e) (d : ℚ[G]) :
    latticeExtend e (etaLattice d) = etaLattice (MonoidAlgebra.mapDomainRingHom ℚ e d) := by
  change latticeExtend e (d • deltaOne (G:=G)) = MonoidAlgebra.mapDomainRingHom ℚ e d • deltaOne (G:=H)
  rw [←latticeExtend_shift e he,latticeExtend_delta e he]

noncomputable def extendEval (e : G →* H) (he : Function.Injective e) (φ : ℚ[H] →+* K)
    {f : G → ℚ} (A : EvalWitness etaLattice (φ.comp (MonoidAlgebra.mapDomainRingHom ℚ e)) f) :
    EvalWitness etaLattice φ (latticeExtend e f) where
  den := MonoidAlgebra.mapDomainRingHom ℚ e A.den
  num := MonoidAlgebra.mapDomainRingHom ℚ e A.num
  regular := A.regular
  certificate := by rw [latticeExtend_shift e he,A.certificate,latticeExtend_eta e he]

theorem extendEval_value (e : G →* H) (he : Function.Injective e) (φ : ℚ[H] →+* K)
    {f : G → ℚ} (A : EvalWitness etaLattice (φ.comp (MonoidAlgebra.mapDomainRingHom ℚ e)) f) :
    (extendEval e he φ A).value = A.value := rfl

#print axioms extendEval_value
end KiwiLean.Speyer.Structure
