import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Any permutation admits an inverting involution stabilizing a prescribed unordered
pair. On their shared cycle the two marked elements are interchanged; on distinct cycles
the marks are fixed. This is the strong inversion property for two-subset stabilizers. -/
namespace KiwiLean.S0047
noncomputable section
open Equiv
variable {α : Type*}

private abbrev Orbits (g : Perm α) := Quotient (Perm.SameCycle.setoid g)
private def orbit (g : Perm α) (x : α) : Orbits g := Quotient.mk _ x
private lemma orbit_eq {g : Perm α} {x y : α} : orbit g x = orbit g y ↔ g.SameCycle x y :=
  Quotient.eq
private lemma orbit_power (g : Perm α) (x : α) (k : ℤ) : orbit g ((g^k) x) = orbit g x :=
  orbit_eq.mpr (Perm.sameCycle_zpow_left.mpr (Perm.SameCycle.refl g x))
private lemma power_apply (g : Perm α) (i j : ℤ) (x : α) :
    (g ^ i) ((g ^ j) x) = (g ^ (i+j)) x := by rw [zpow_add]; rfl

private lemma reflected_power {g : Perm α} {a b : α} (hb : g.SameCycle a b)
    {i j : ℤ} (h : (g^i) a = (g^j) a) : (g ^ (-i)) b = (g ^ (-j)) b := by
  have hn := congrArg (g ^ (-(i+j)) : Perm α) h
  rw [power_apply, power_apply, show -(i+j)+i = -j by omega,
    show -(i+j)+j = -i by omega] at hn
  obtain ⟨k,rfl⟩ := hb
  rw [power_apply,power_apply,add_comm (-i) k,add_comm (-j) k,←power_apply,←power_apply]
  exact congrArg (g^k : Perm α) hn.symm

private lemma orbit_reflection (g : Perm α) (c p : Orbits g → α)
    (hc : ∀ q, orbit g (c q) = q) (hp : ∀ q, orbit g (p q) = q) :
    ∃ h : Perm α, Function.Involutive h ∧ (∀ x, h (g x) = g⁻¹ (h x)) ∧ ∀ q, h (c q) = p q := by
  classical
  have hx (x : α) : g.SameCycle (c (orbit g x)) x := orbit_eq.mp (hc _)
  let expo (x : α) : ℤ := (hx x).choose
  have he (x : α) : (g ^ expo x) (c (orbit g x)) = x := (hx x).choose_spec
  let f (x : α) : α := (g ^ (- expo x)) (p (orbit g x))
  have hcp (q) : g.SameCycle (c q) (p q) := orbit_eq.mp ((hc q).trans (hp q).symm)
  have f_apply (q) (i : ℤ) : f ((g^i) (c q)) = (g^(-i)) (p q) := by
    have H := (orbit_power g (c q) i).trans (hc q)
    have h := he ((g^i) (c q))
    rw [H] at h
    change (g ^ (- expo _)) (p _) = _
    rw [H]
    exact reflected_power (hcp q) h
  have invol : Function.Involutive f := by
    intro x
    set q := orbit g x
    let i := expo x
    have hai : (g^i) (c q) = x := he x
    obtain ⟨k,hk⟩ := hcp q
    conv_lhs => rw [←hai, f_apply, ←hk, power_apply, f_apply, ←hk, power_apply]
    rwa [show -(-i+k)+k = i by omega]
  have commute (x) : f (g x) = g⁻¹ (f x) := by
    let i := expo x
    let q := orbit g x
    have hai : (g^i) (c q) = x := he x
    have gs (x : α) : g ((g^i) x) = (g^(1+i)) x := by simpa only [zpow_one] using power_apply g 1 i x
    have gi (x : α) : g⁻¹ ((g^(-i)) x) = (g^(-1-i)) x := by
      simpa only [zpow_neg_one,sub_eq_add_neg] using power_apply g (-1) (-i) x
    rw [←hai, gs, f_apply, f_apply, gi]
    rw [show -(1+i) = -1-i by omega]
  refine ⟨⟨f,f,invol,invol⟩,invol,commute,?_⟩
  intro q
  change f (c q) = p q
  simpa only [zpow_zero, Equiv.Perm.one_apply, neg_zero] using f_apply q 0

/-- Strong reality relative to the stabilizer of an unordered pair. -/
theorem exists_pair_reversal (g : Perm α) (a b : α) :
    ∃ h : Perm α, Function.Involutive h ∧ (∀ x, h (g x) = g⁻¹ (h x)) ∧
      ((h a = a ∧ h b = b) ∨ (h a = b ∧ h b = a)) := by
  classical
  let c (q : Orbits g) : α := if q = orbit g a then a else if q = orbit g b then b else q.out
  let p (q : Orbits g) : α := if q = orbit g a ∧ q = orbit g b then b else c q
  have hc (q) : orbit g (c q) = q := by
    dsimp only [c]
    split_ifs with ha hb
    · exact ha.symm
    · exact hb.symm
    · exact Quotient.out_eq q
  have hp (q) : orbit g (p q) = q := by
    dsimp only [p]; split_ifs with h
    · exact h.2.symm
    · exact hc q
  obtain ⟨h,hh,hinv,hm⟩ := orbit_reflection g c p hc hp
  refine ⟨h,hh,hinv,?_⟩
  by_cases hab : orbit g a = orbit g b
  · have H : h a = b := by simpa [c,p,hab] using hm (orbit g a)
    exact Or.inr ⟨H, H ▸ hh a⟩
  · left
    exact ⟨by simpa [c,p,hab] using hm (orbit g a),by simpa [c,p,Ne.symm hab] using hm (orbit g b)⟩
#print axioms exists_pair_reversal

end
end KiwiLean.S0047
