import KiwiLean.R418.AdmissibleSetPalettes

/-! A finite collection of infinite weighted local type spaces provides one honest
finite palette at every weight at any positive radius where each type series converges.
The local type spaces need not be finite and need not be in bijection across shells. -/
namespace KiwiLean.R418
open Finset OccupiedSetPattern
variable {ι Γ α β : Type*} [Group Γ]

theorem PaletteTransport.push_injective {ρ : Γ→*Equiv.Perm ι} {P : ι→Type*}
    (F : PaletteTransport ρ P) (g : Γ) (i j : ι) (e : ρ g i=j) : Function.Injective (F.push g i j e) := by
  have v : ρ g⁻¹ j=i := by rw [←e,map_inv]; exact (ρ g).symm_apply_apply i
  have w : ρ (g⁻¹*g) i=i := by simp
  have back (x : P i) : F.push g⁻¹ j i v (F.push g i j e x)=x := by
    rw [←F.comp g⁻¹ g i j i e v w]
    simp only [inv_mul_cancel] at *
    exact F.unit i _ x
  exact fun x y h=>(back x).symm.trans ((congrArg (F.push g⁻¹ j i v) h).trans (back y))

/-- Genuine ambient transport identifies admissible type spaces between conjugate
cells. Here we only need the injection in the indicated direction. -/
noncomputable def admissible_block_embedding {G : Subgroup (Equiv.Perm α)} {π : α→β} (P : AdmissibleSets G π)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) {c d : β} (hit : ρ g c=d) (n : ℕ) : P.Palette (cells π c) n ↪ P.Palette (cells π d) n := by
  let F:=P.transport (MonoidHom.id G) ρ (cells π) (fun _=>n) (fun h i=>cell_image π ρ commute h i) (fun _ _=>rfl)
  exact ⟨F.push g c d hit,F.push_injective g c d hit⟩

/-- Finite many species of shells; each source weight-level embeds in the same
finite tag budget, whose positive ordinary tag series remains summable. -/
theorem finite_spectral_budget {κ : Type*} [Finite κ] (D : κ→Type*) (mass : ∀i,D i→ℕ) {z : ℝ} (hz : 0<z)
    (sums : ∀i,Summable (fun x : D i=>z^(mass i x))) :
    ∃K : ℕ→ℕ,(∀i n,Nonempty ({a : D i // mass i a=n} ↪ Fin (K n))) ∧
      Summable (fun t : Tag K=>z^(t.1+1)) := by
  classical
  let X := (i : κ)×D i
  let f (x:X) := mass x.1 x.2
  have sx : Summable (fun x:X=>z^f x) := (summable_sigma_of_nonneg (fun _=>pow_nonneg hz.le _)).mpr
    ⟨sums,Summable.of_finite⟩
  let A (n:ℕ) := {x : X // f x=n}
  have fin (n) : Finite (A n) := Finite.of_summable_const (pow_pos hz n)
    ((sx.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : A n→X))).congr (fun x=>congrArg (z^·) x.property))
  let (n:ℕ) : Fintype (A n) := @Fintype.ofFinite _ (fin n)
  let K (n:ℕ) := Fintype.card (A n)
  refine ⟨K,?_,?_⟩
  · intro i n
    let embed : {a : D i // mass i a=n}↪A n :=
      ⟨fun x=>⟨⟨i,x.val⟩,x.property⟩,fun a b e=>Subtype.ext (sigma_mk_injective (congrArg Subtype.val e))⟩
    exact ⟨embed.trans (Fintype.equivFin (A n)).toEmbedding⟩
  · let code (t : Tag K) : X := ((Fintype.equivFin (A (t.1+1))).symm t.2).val
    have deg (t:Tag K) : f (code t)=t.1+1 := ((Fintype.equivFin (A (t.1+1))).symm t.2).property
    have inj : Function.Injective code := by
      rintro ⟨n,a⟩ ⟨m,b⟩ e
      have eq : n=m := Nat.succ.inj ((deg ⟨n,a⟩).symm.trans ((congrArg f e).trans (deg ⟨m,b⟩)))
      subst m
      exact congrArg (Sigma.mk n) ((Fintype.equivFin (A (n+1))).symm.injective (Subtype.ext e))
    exact (sx.comp_injective inj).congr (fun t=>congrArg (z^·) (deg t))

#print axioms admissible_block_embedding
#print axioms finite_spectral_budget
end KiwiLean.R418
