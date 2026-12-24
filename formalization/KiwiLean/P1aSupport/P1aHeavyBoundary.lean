module

public import KiwiLean.P1aSupport.P1aMarkerBoundary

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

/-- When all merged colors are heavy, balance all but the last one.
Its cell mass is forced by the exact cell and point totals. -/
theorem capped_point_of_heavy_test
    {P V X H : Type*} [Fintype P] [Nonempty P] [Fintype X] [Fintype H] [DecidableEq H]
    [TopologicalSpace V] (e : P≃P) (col : X→Option H) (k : ℕ)
    (hcard : Fintype.card X=Fintype.card P*k)
    (hHeavy : ∀ i,Fintype.card P≤colorStock col i)
    (htop : MarkerTestHasZero (V := V) (H := H) e 1 (fun _ : Empty => 0)) :
    CappedPointProperty (V := V) e col (Fintype.card H+1) k := by
  intro F hF he
  let p := Fintype.card P
  have hp : (p:ℝ)≠0 := by exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let A (v : SiteConfiguration P V) (l : P) (i : H) :=
    colorMass col ((F v).val l) (some i)-(colorStock col (some i):ℝ)/p
  let B (_ : SiteConfiguration P V) (_ : P) (_ : Empty) := (0:ℝ)
  have hc (l : P) (x : X) : Continuous (fun v => (F v).val l x) :=
    (continuous_apply x).comp ((continuous_apply l).comp (continuous_subtype_val.comp hF))
  have hAl (l : P) (i : H) : Continuous (fun v => A v l i) :=
    (colorMass_continuous col _ (hc l) (some i)).sub continuous_const
  have hAe (v : SiteConfiguration P V) (l : P) (i : H) : A (relabelSite e v) l i=A v (e l) i := by
    unfold A
    rw [he]
    rfl
  have hAs (v : SiteConfiguration P V) (i : H) : ∑ l,A v l i=0 := by
    unfold A
    rw [Finset.sum_sub_distrib,colorMass_sum_cells col (F v).val (F v).property.2.1]
    simp [Finset.sum_const,nsmul_eq_mul,←show p=Fintype.card P from rfl,mul_comm (p:ℝ),hp]
  obtain ⟨v,h0,_⟩ := htop A B hAl (fun _ _ => continuous_const) hAe (fun _ _ _ => rfl)
    hAs (fun _ _ _ => le_rfl) (fun _ _ I _ => by simp [Subsingleton.elim I ∅]) (fun _ i => i.elim)
  let u := (F v).val
  have hother (l : P) (i : H) : colorMass col (u l) (some i) = (colorStock col (some i):ℝ)/p :=
    sub_eq_zero.mp (h0 l i)
  have hAll (l : P) (i : Option H) : colorMass col (u l) i = (colorStock col i:ℝ)/p := by
    cases i with
    | some i => exact hother l i
    | none =>
      have Hs := colored_sum col (u l)
      rw [Fintype.sum_option,(F v).property.2.2] at Hs
      simp_rw [hother l,←Finset.sum_div] at Hs
      have HC := congrArg (fun q : ℕ => (q:ℝ)) (sum_colorStocks col)
      rw [Fintype.sum_option,hcard,Nat.cast_add,Nat.cast_mul] at HC
      simp only [Nat.cast_sum] at HC
      apply (eq_div_iff hp).mpr
      have Hm := congrArg (fun z : ℝ => z*p) Hs
      rw [add_mul,div_mul_cancel₀ _ hp] at Hm
      change (colorStock col none:ℝ)+(∑ i : H,(colorStock col (some i):ℝ))=(p:ℝ)*k at HC
      linarith
  refine ⟨v,fun l => ?_⟩
  have H (i : Option H) : 1≤colorMass col (u l) i := by
    rw [hAll,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
    exact_mod_cast hHeavy i
  simp [cappedMass,u,min_eq_right (H _)]

#print axioms capped_point_of_heavy_test
end KiwiLean.P1a
