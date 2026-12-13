import KiwiLean.R001.CapCone

/-! Divisor induction for unprojected cap patterns. Centering at residue zero
is our representative modulo constant functions. -/

namespace KiwiLean.R001
open scoped BigOperators

private theorem cone_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (A : V →ₗ[ℚ] W) {S : Set V} {T : Set W}
    (h : ∀ v ∈ S, A v ∈ T) {v : V} (hv : NonnegGenerated S v) :
    NonnegGenerated T (A v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | basic hv => exact .basic (h _ hv)
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | smul hq _ hh => rw [map_smul]; exact hh.smul hq

private theorem cone_lift {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (A : V →ₗ[ℚ] W) {S : Set V} {T : Set W}
    (h : ∀ w ∈ T, ∃ v ∈ S, A v = w) {w : W} (hw : NonnegGenerated T w) :
    ∃ v, NonnegGenerated S v ∧ A v = w := by
  induction hw with
  | zero => exact ⟨0,.zero,map_zero _⟩
  | basic hw =>
    obtain ⟨v,hv,he⟩ := h _ hw
    exact ⟨v,.basic hv,he⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨v,hv,he⟩ := h₁
    obtain ⟨w,hw,he'⟩ := h₂
    exact ⟨v+w,hv.add hw,by rw [map_add,he,he']⟩
  | smul hq _ hh =>
    obtain ⟨v,hv,he⟩ := hh
    exact ⟨_ • v,hv.smul hq,by rw [map_smul,he]⟩

/-- Unprojected cap residue functions on their native modulus. -/
def capRaw (n p : ℕ) [NeZero p] : Set (ZMod p → ℚ) :=
  {v | ∃ (b : Bool) (U : ℕ) (u : (ZMod p)ˣ), 0 < U ∧ v =
    fun x ↦ (if b then minusCapResidue n U else plusCapResidue n U) ((u : ZMod p) * x)}

/-- Read a rational residue function on integer dilations, with its constant
part normalized by subtracting the value at zero. -/
def centerNat (p : ℕ) : (ZMod p → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f k := f (k : ZMod p) - f 0
  map_add' f g := by funext k; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Generators of all admissible positive cap periods dividing the target. -/
def divisorCaps (n N : ℕ) : Set (ℕ → ℚ) :=
  {v | ∃ (p : ℕ) (hp : 2 ≤ p), p ∣ N ∧
    ∃ f : ZMod p → ℚ, letI : NeZero p := ⟨by omega⟩;
                        f ∈ capRaw n p ∧ centerNat p f = v}

private theorem divisorCaps_mono {n d N : ℕ} (h : d ∣ N) :
    divisorCaps n d ⊆ divisorCaps n N := by
  rintro _ ⟨p,hp,hpd,f,hf,he⟩
  exact ⟨p,hp,hpd.trans h,f,hf,he⟩

private theorem centerNat_factor {N d : ℕ} {f : ZMod N → ℚ}
    (hd : 0 < d) (hf : Function.Periodic f (d : ZMod N)) :
    ∃ g : ZMod d → ℚ, centerNat d g = centerNat N f := by
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun x ↦ f (x.val : ZMod N), ?_⟩
  have H (k : ℕ) : f ((k % d : ℕ) : ZMod N) = f (k : ZMod N) := by
    have hh := hf.nsmul (k/d) ((k%d : ℕ) : ZMod N)
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, mul_comm (k/d) d,
      Nat.mod_add_div] at hh
    exact hh.symm
  funext k
  change f (((k : ZMod d).val : ℕ) : ZMod N) - f (((0 : ZMod d).val : ℕ) : ZMod N) = _
  rw [ZMod.val_natCast, H, ZMod.val_zero, Nat.cast_zero]
  rfl

/-- Assemble the exact-order matches and all divisor corrections. The
generators in the conclusion are the original, unprojected cap formulas. -/
theorem divisorCaps_complete (n N : ℕ) (hN : 0 < N) (f : ZMod N → ℚ) :
    NonnegGenerated (divisorCaps n N) (centerNat N f) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN1 : N = 1
    · subst N
      have he : centerNat 1 f = 0 := by
        funext k
        change f (k : ZMod 1) - f 0 = 0
        rw [Subsingleton.elim (k : ZMod 1) 0, sub_self]
      rw [he]
      exact .zero
    have hN2 : 2 ≤ N := by omega
    have : NeZero N := ⟨by omega⟩
    obtain ⟨w,hw,he⟩ : ∃ w, NonnegGenerated (capRaw n N) w ∧
        exactOrderLinear w = exactOrder f := by
      apply cone_lift exactOrderLinear _ (capCone_exactOrder n hN2 f)
      rintro _ ⟨b,U,u,hU,rfl⟩
      exact ⟨_,⟨b,U,u,hU,rfl⟩,exactOrderLinear_apply _⟩
    have hW : NonnegGenerated (divisorCaps n N) (centerNat N w) :=
      cone_map (T := divisorCaps n N) (centerNat N) (fun v hv ↦ ⟨N,hN2,dvd_refl N,v,hv,rfl⟩) hw
    have hres : f - w ∈ lowerPeriodSpan N := by
      apply (exactOrder_eq_zero_iff _).mp
      rw [← exactOrderLinear_apply, map_sub, he, exactOrderLinear_apply, sub_self]
    have small (v : ZMod N → ℚ) (d : ℕ) (hd : d ∈ properPeriods N)
        (hp : Function.Periodic v (d : ZMod N)) :
        NonnegGenerated (divisorCaps n N) (centerNat N v) := by
      obtain ⟨hlt,hpos,hdv⟩ := (mem_properPeriods d).mp hd
      obtain ⟨g,hg⟩ := centerNat_factor hpos hp
      rw [← hg]
      exact cone_map LinearMap.id (fun _ hx ↦ divisorCaps_mono hdv hx) (ih d hlt hpos g)
    have hlow : NonnegGenerated (divisorCaps n N) (centerNat N (f-w)) := by
      suffices hh : NonnegGenerated (divisorCaps n N) (centerNat N (f-w)) ∧
          NonnegGenerated (divisorCaps n N) (-(centerNat N (f-w))) from hh.1
      refine Submodule.span_induction (p := fun v _ ↦
        NonnegGenerated (divisorCaps n N) (centerNat N v) ∧
        NonnegGenerated (divisorCaps n N) (-(centerNat N v))) ?_ ?_ ?_ ?_ hres
      · rintro v ⟨d,hd,hper⟩
        refine ⟨small v d hd hper, ?_⟩
        rw [← map_neg]
        exact small (-v) d hd (fun x ↦ congrArg Neg.neg (hper x))
      · simp only [map_zero, neg_zero]
        exact ⟨.zero,.zero⟩
      · intro x y _ _ hx hy
        rw [map_add,neg_add]
        exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩
      · intro c v _ hv
        rw [map_smul]
        by_cases hc : 0 ≤ c
        · exact ⟨hv.1.smul hc, by simpa only [smul_neg] using hv.2.smul hc⟩
        · have hn : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
          exact ⟨by simpa only [neg_smul, smul_neg, neg_neg] using hv.2.smul hn,
            by simpa only [neg_smul] using hv.1.smul hn⟩
    rw [map_sub] at hlow
    simpa only [sub_add_cancel] using hlow.add hW

/-- All rational residue values are matched modulo constants after one
positive denominator is cleared, with nonnegative integer cap copies. -/
theorem divisorCaps_integral (n N : ℕ) (hN : 0 < N) (f : ZMod N → ℚ) :
    ∃ (D : ℕ) (l : List (ℕ × (ℕ → ℚ))), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ divisorCaps n N) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum = (D : ℚ) • centerNat N f :=
  NonnegGenerated.exists_integral_certificate (divisorCaps_complete n N hN f)

/-- Even for a constant target one may require copies of a specified cap
of the full denominator. Correct the residual after including that cap. -/
theorem divisorCaps_integral_with_cap (n N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (f v : ZMod N → ℚ) (hv : v ∈ capRaw n N) :
    ∃ (D : ℕ) (l : List (ℕ × (ℕ → ℚ))), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ divisorCaps n N) ∧ centerNat N v ∈ divisorCaps n N ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum + (D : ℚ) • centerNat N v =
        (D : ℚ) • centerNat N f := by
  obtain ⟨D,l,hD,hl,he⟩ := divisorCaps_integral n N (by omega) (f-v)
  refine ⟨D,l,hD,hl,⟨N,hN,dvd_refl N,v,hv,rfl⟩,?_⟩
  rw [he, ← smul_add, ← map_add, sub_add_cancel]

#print axioms divisorCaps_integral_with_cap
#print axioms divisorCaps_integral

end KiwiLean.R001
