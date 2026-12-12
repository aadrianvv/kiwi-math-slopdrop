module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerTropical
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

theorem compact_tropical_fiber {n : ℕ} {S : Set (XSpace (n+1))}
    (hk : IsCompact S) (y : XSpace n) :
    IsCompact {t : ℝ | Fin.cons t y∈S} := by
  have H : Continuous (axisTail n) := (axisTail n).continuous_of_finiteDimensional
  have J : IsClosed {x : XSpace (n+1) | axisTail n x=y} := isClosed_eq H continuous_const
  have h := (hk.inter_right J).image (continuous_apply 0)
  convert h using 1
  ext t
  change Fin.cons t y∈S ↔ t∈(fun x : XSpace (n+1)=>x 0) '' (S∩{x | axisTail n x=y})
  constructor
  · intro hn
    exact ⟨Fin.cons t y,⟨hn,rfl⟩,rfl⟩
  · rintro ⟨x,⟨hx,hxy⟩,rfl⟩
    change Fin.tail x=y at hxy
    rw [←hxy,Fin.cons_self_tail]
    exact hx

theorem compact_tropical_fiber_eq {n : ℕ} {S : Set (XSpace (n+1))}
    (hk : IsCompact S) (ht : TropicalClosed S) (y : XSpace n)
    (hy : y∈axisTail n '' S) :
    ∃ a b, a≤b ∧ {t : ℝ | Fin.cons t y∈S}=Icc a b := by
  let V : Set ℝ := {t | Fin.cons t y∈S}
  have hn : V.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨x 0,?_⟩
    change Fin.cons (x 0) (Fin.tail x)∈S
    rwa [Fin.cons_self_tail]
  have H := compact_tropical_fiber hk y
  obtain ⟨a,ha,ha'⟩ := H.exists_isLeast hn
  obtain ⟨b,hb,hb'⟩ := H.exists_isGreatest hn
  have hc := tropicalClosed_fiber_interval ht y
  exact ⟨a,b,ha' hb,subset_antisymm (fun _ hx=>⟨ha' hx,hb' hx⟩) (hc.out ha hb)⟩

/-- Bounded-cell Euler integration equals one on a nonempty compact
tropically convex region. This is a purely arithmetic Fubini proof. -/
theorem tropical_compact_euler_one (n : ℕ) {I : Type*} [Fintype I] (P : I→EulerChart n)
    (hne : ∀ i,(P i).carrier.Nonempty) (c : I→ℚ) {S : Set (XSpace n)}
    (hk : IsCompact S) (ht : TropicalClosed S) (hn : S.Nonempty)
    (H : ∀ x, ∑ i,c i*indicator (P i).carrier x = indicator S x) :
    ∑ i,c i*(-1:ℚ)^(P i).dim=1 := by
  induction n generalizing c with
  | zero =>
    have Hm (i : I) : (0 : XSpace 0)∈(P i).carrier := by
      obtain ⟨x,hx⟩ := hne i
      rwa [Subsingleton.elim (0 : XSpace 0) x]
    have Hn : (0 : XSpace 0)∈S := by
      obtain ⟨x,hx⟩ := hn
      rwa [Subsingleton.elim (0 : XSpace 0) x]
    have Hd (i : I) : (P i).dim=0 := Module.finrank_zero_of_subsingleton
    have he (i : I) : indicator (P i).carrier (0 : XSpace 0)=1 := ite_eq_left (Hm i)
    have heS : indicator S (0 : XSpace 0)=1 := ite_eq_left Hn
    simpa only [Hd,pow_zero,mul_one,he,heS] using H 0
  | succ n ih =>
    let s (i : I) : ℚ := if axisZero n∈(P i).direction then -1 else 1
    have Htail (y : XSpace n) :
        ∑ i,(c i*s i)*indicator (P i).project.carrier y = indicator (axisTail n '' S) y := by
      choose Q hQ he using fun i=>finite_open_chart_fiber (P i) y
      have E (t : ℝ) : ∑ i,c i*indicator (Q i).carrier t = indicator S (Fin.cons t y) := by
        simpa only [hQ,eulerFiber,indicator,mem_ofPred_eq] using H (Fin.cons t y)
      have EU : ∑ i,c i*(Q i).euler = indicator (axisTail n '' S) y := by
        by_cases hy : y∈axisTail n '' S
        · obtain ⟨a,b,hab,hs⟩ := compact_tropical_fiber_eq hk ht y hy
          rw [indicator,ite_eq_left hy]
          apply euler_closed_interval_relation Q c a b hab
          intro t
          rw [E,indicator,indicator]
          have he : Fin.cons t y∈S ↔ t∈Icc a b := by rw [←hs]; rfl
          rw [he]
        · rw [indicator,ite_eq_right hy]
          apply open_line_euler_relation Q c
          intro t
          rw [E,indicator,ite_eq_right]
          intro h
          exact hy ⟨_,h,rfl⟩
      simpa only [he,←mul_assoc] using EU
    have hn' (i : I) : (P i).project.carrier.Nonempty := by
      obtain ⟨x,hx⟩ := hne i
      rw [project_carrier]
      exact ⟨_,x,hx,rfl⟩
    have H' := ih (fun i=>(P i).project) hn' _ (hk.image (axisTail n).continuous_of_finiteDimensional)
      ht.tail (hn.image _) Htail
    convert H' using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [dim_project,pow_add]
    by_cases hz : axisZero n∈(P i).direction <;> simp [s,hz]

#print axioms tropical_compact_euler_one
end KiwiLean.Speyer.Structure.Cells
