import KiwiLean.S0047.SlonimOrbit

/-! The sign twist of the staircase tabloid permutation representation injects into
the prescribed cyclic Specht square, not merely into its ambient tensor square. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma cyclic_single_support {n d : ℕ} (t : Fin n → Fin d) (x : WordSpace n d)
    (hx : x ∈ (cyclic (wordRep n d) (Pi.single t (1:ℂ))).toSubmodule)
    (w : Fin n → Fin d) (hw : ¬ wordOrbit t w) : x w = 0 := by
  classical
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    change wordRep n d g (Pi.single t 1) w = 0
    rw [wordRep_single]
    exact Pi.single_eq_of_ne (fun he => hw ⟨g⁻¹,he⟩) _
  | zero => rfl
  | add y z _ _ hy hz => simp only [Pi.add_apply,hy,hz,add_zero]
  | smul c z _ hz => simp only [Pi.smul_apply,hz,smul_zero]

def tabloidOrbit (m : ℕ) := cyclic (wordRep (staircase m).card ((staircase m).colLen 0))
  (Pi.single (repeatedTarget m) (1:ℂ))

def switchTwist {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Equiv.Perm (Fin n)) V} {σ : Representation ℂ (Equiv.Perm (Fin n)) W}
    (f : Representation.IntertwiningMap ρ (signTwist σ)) : Representation.IntertwiningMap (signTwist ρ) σ where
  toLinearMap := f.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have H := LinearMap.congr_fun (f.isIntertwining' g) x
    change f (ρ g x) = signC g • σ g (f x) at H
    change f (signC g • ρ g x) = σ g (f x)
    rw [map_smul,H,smul_smul,signC_mul_self,one_smul]

def embedding (m : ℕ) : Representation.IntertwiningMap
    (signTwist (tabloidOrbit m).toRepresentation) (staircaseCyclic m).toRepresentation := by
  let σ := signTwist (staircaseCyclic m).toRepresentation
  let T := orbitSynthesis σ (base m) (repeatedTarget m)
  let inc : Representation.IntertwiningMap (tabloidOrbit m).toRepresentation
    (wordRep (staircase m).card ((staircase m).colLen 0)) := {
    toLinearMap := (tabloidOrbit m).toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  exact switchTwist (T.comp inc)

theorem embedding_injective (m : ℕ) : Function.Injective (embedding m) := by
  classical
  obtain ⟨J⟩ := staircase_sign_equiv m
  obtain ⟨c,hc,hQ⟩ := base_quotient m J
  let σ := signTwist (staircaseCyclic m).toRepresentation
  let Q := dominatedQuotient m J
  let t := repeatedTarget m
  apply (embedding m).toLinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change embedding m x = 0 at hx
  apply Subtype.ext
  funext w
  change x.val w = 0
  by_cases hw : wordOrbit t w
  · have e := orbitSynthesis_quotient σ Q (base m) t c hQ x.val w
    change Q (embedding m x) w = _ at e
    rw [hx,map_zero] at e
    obtain ⟨g,hg⟩ := hw
    have hcard : 0 < (Finset.univ.filter fun k : Equiv.Perm (Fin (staircase m).card) =>
        t ∘ (k⁻¹ : Equiv.Perm _) = w).card := Finset.card_pos.mpr ⟨g⁻¹,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa only [inv_inv] using hg.symm⟩⟩
    exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hcard.ne') hc)
  · exact cyclic_single_support t x.val x.property w hw

#print axioms embedding_injective
end
end KiwiLean.S0047.Slonim
