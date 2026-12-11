module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRowChart

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def centerAnchor (x : Fin n → ℝ) : RealZeroSum n :=
  ⟨fun i => anchor x i - ((∑ i, anchor x i) / ((n+1 : ℕ):ℝ)),by
    change (∑ i : Fin (n+1), (anchor x i - ((∑ j : Fin (n+1), anchor x j) / ((n+1 : ℕ):ℝ)))) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp; ring⟩

noncomputable def uncenter (x : RealZeroSum n) : Fin n → ℝ :=
  fun i => x.val i.succ-x.val 0

@[simp] theorem uncenter_center (x : Fin n → ℝ) : uncenter (centerAnchor x) = x := by
  funext i
  change (anchor x i.succ - _) - (anchor x 0 - _) = x i
  simp [anchor]

theorem uncenter_inj : Function.Injective (uncenter (n:=n)) := by
  intro x y he
  have H (i : Fin (n+1)) : x.val i-y.val i=x.val 0-y.val 0 := by
    refine Fin.cases rfl (fun j => ?_) i
    have H := congrFun he j
    change x.val j.succ-x.val 0 = y.val j.succ-y.val 0 at H
    linarith
  have Hx : ∑ i, x.val i = 0 := x.property
  have Hy : ∑ i, y.val i = 0 := y.property
  have Es := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => H i)
  rw [Finset.sum_sub_distrib,Hx,Hy,sub_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Es
  have z : x.val 0-y.val 0=0 := (mul_eq_zero.mp Es.symm).resolve_left (by positivity)
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp ((H i).trans z)

theorem centerAnchor_bij : Function.Bijective (centerAnchor (n:=n)) :=
  ⟨fun _ _ H => by simpa only [uncenter_center] using congrArg uncenter H,
    fun x => ⟨uncenter x, uncenter_inj (uncenter_center _)⟩⟩

theorem diffRow_center (x : Fin n → ℝ) (i j : Fin (n+1)) :
    diffRow i j (centerAnchor x) = anchor x i-anchor x j := by
  change (anchor x i-_) - (anchor x j-_) = _
  ring

#print axioms centerAnchor_bij
end KiwiLean.Speyer.Structure.Cells
