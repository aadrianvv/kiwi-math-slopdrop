module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerLine
public import KiwiLean.SpeyerP2bcSupport.P2bEulerChartBase

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

theorem EulerChart.carrier_convex {n : ℕ} (P : EulerChart n) : Convex ℝ P.carrier := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨a • u+b • v,P.convex_window hu hv ha hb hab,?_⟩
  funext j
  change P.origin j+(a*u.val j+b*v.val j) = a*(P.origin j+u.val j)+b*(P.origin j+v.val j)
  linear_combination -(P.origin j)*hab

theorem eulerFiber_convex {n : ℕ} (P : EulerChart (n+1)) (y : XSpace n) :
    Convex ℝ (eulerFiber P.carrier y) := by
  intro r hr s hs a b ha hb hab
  have H := P.carrier_convex hr hs ha hb hab
  have E : Fin.cons (a • r+b • s) y = a • Fin.cons r y + b • Fin.cons s y := by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · simp
    · change y i=a*y i+b*y i
      linear_combination -(y i)*hab
  change Fin.cons (a • r+b • s) y ∈ P.carrier
  rwa [E]

theorem eulerFiber_bounds {n : ℕ} (P : EulerChart (n+1)) (y : XSpace n) :
    BddBelow (eulerFiber P.carrier y) ∧ BddAbove (eulerFiber P.carrier y) := by
  have H : eulerFiber P.carrier y ⊆ (fun x : XSpace (n+1)=>x 0) '' P.carrier := by
    intro t ht
    exact ⟨Fin.cons t y,ht,by simp⟩
  exact ⟨(P.bounded_carrier 0).1.mono H,(P.bounded_carrier 0).2.mono H⟩

theorem eulerFiber_open {n : ℕ} (P : EulerChart (n+1)) (y : XSpace n)
    (hy : (eulerFiber P.carrier y).Nonempty) (hV : axisZero n∈P.direction) :
    IsOpen (eulerFiber P.carrier y) := by
  obtain ⟨t,ht⟩ := hy
  obtain ⟨u,hu,HE⟩ := ht
  change P.origin+u.val = Fin.cons t y at HE
  let e : P.direction := ⟨axisZero n,hV⟩
  let f (z : ℝ) : P.direction := u+(z-t) • e
  have cf : Continuous f := continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have he (z : ℝ) : P.origin+(f z).val = Fin.cons z y := by
    have H : P.origin+(f z).val = Fin.cons t y+(z-t) • axisZero n := by
      change P.origin+(u.val+(z-t) • axisZero n) = _
      rw [←add_assoc,HE]
    rw [H]
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · simp [axisZero]
    · simp [axisZero]
  have E : eulerFiber P.carrier y = f ⁻¹' P.window := by
    ext z
    constructor
    · rintro ⟨v,hv,hv'⟩
      have hh : v=f z := Subtype.ext (add_left_cancel (hv'.trans (he z).symm))
      change f z ∈ P.window
      exact hh ▸ hv
    · intro hz
      exact ⟨f z,hz,he z⟩
  rw [E]
  exact P.open_window.preimage cf

theorem eulerFiber_subsingleton {n : ℕ} (P : EulerChart (n+1)) (y : XSpace n)
    (hV : axisZero n∉P.direction) :
    (eulerFiber P.carrier y).Subsingleton := by
  intro r hr s hs
  obtain ⟨u,hu,H⟩ := hr
  obtain ⟨v,hv,J⟩ := hs
  have E : u.val-v.val = (r-s) • axisZero n := by
    have W : u.val-v.val = Fin.cons r y-Fin.cons s y := by rw [← H,← J,add_sub_add_left_eq_sub]
    rw [W]
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · simp [axisZero]
    · simp [axisZero]
  by_contra hn
  apply hV
  have H := P.direction.sub_mem u.property v.property
  have hn' := sub_ne_zero.mpr hn
  rw [E] at H
  have Q := P.direction.smul_mem (r-s)⁻¹ H
  simpa only [smul_smul,inv_mul_cancel₀ hn',one_smul] using Q

theorem open_bounded_ordConnected_interval (S : Set ℝ)
    (ho : IsOpen S) (hc : S.OrdConnected) (h₁ : BddBelow S) (h₂ : BddAbove S)
    (hn : S.Nonempty) : ∃ a b, a<b ∧ S=Ioo a b := by
  have le : S⊆Icc (sInf S) (sSup S) := subset_Icc_csInf_csSup h₁ h₂
  have le' : S⊆Ioo (sInf S) (sSup S) := by
    have H := interior_mono le
    rwa [ho.interior_eq,interior_Icc] at H
  obtain ⟨q,hq⟩ := hn
  have hNe : S.Nonempty := ⟨q,hq⟩
  have eq : S=Ioo (sInf S) (sSup S) := by
    apply subset_antisymm le'
    intro t ht
    obtain ⟨r,hr,hrt⟩ := (csInf_lt_iff h₁ hNe).mp ht.1
    obtain ⟨s,hs,hts⟩ := (lt_csSup_iff h₂ hNe).mp ht.2
    exact hc.out hr hs ⟨hrt.le,hts.le⟩
  exact ⟨_,_,(le' hq).1.trans (le' hq).2,eq⟩

theorem finite_open_chart_fiber {n : ℕ} (P : EulerChart (n+1)) (y : XSpace n) :
    ∃ Q : OpenLinePiece, Q.carrier=eulerFiber P.carrier y ∧
      Q.euler=(if axisZero n∈P.direction then -1 else 1)*indicator P.project.carrier y := by
  have E : y∈P.project.carrier ↔ (eulerFiber P.carrier y).Nonempty := by
    rw [project_carrier]
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨v 0,?_⟩
      change Fin.cons (v 0) (Fin.tail v)∈P.carrier
      rwa [Fin.cons_self_tail]
    · rintro ⟨t,ht⟩
      exact ⟨Fin.cons t y,ht,by rfl⟩
  by_cases hy : (eulerFiber P.carrier y).Nonempty
  · have H := E.mpr hy
    by_cases hz : axisZero n∈P.direction
    · obtain ⟨a,b,hab,h⟩ := open_bounded_ordConnected_interval _
        (eulerFiber_open P y hy hz) (eulerFiber_convex P y).ordConnected
        (eulerFiber_bounds P y).1 (eulerFiber_bounds P y).2 hy
      exact ⟨.interval a b hab,h.symm,by simp [OpenLinePiece.euler,indicator,H,hz]⟩
    · obtain ⟨t,ht⟩ := hy
      have h := eulerFiber_subsingleton P y hz
      have Q : ({t}:Set ℝ)=eulerFiber P.carrier y := by
        ext u
        exact ⟨fun h=>by rw [mem_singleton_iff.mp h]; exact ht,fun hu=>h hu ht⟩
      exact ⟨.point t,Q,by simp [OpenLinePiece.euler,indicator,H,hz]⟩
  · have H : y∉P.project.carrier := fun h=>hy (E.mp h)
    exact ⟨.empty,(not_nonempty_iff_eq_empty.mp hy).symm, by simp [OpenLinePiece.euler,indicator,H]⟩

theorem open_chart_euler_relation (n : ℕ) {I : Type*} [Fintype I] (P : I→EulerChart n)
    (hne : ∀ i,(P i).carrier.Nonempty) (c : I→ℚ)
    (H : ∀ x,∑ i,c i*indicator (P i).carrier x=0) :
    ∑ i,c i*(-1:ℚ)^(P i).dim=0 := by
  induction n generalizing c with
  | zero =>
    have Hm (i : I) : (0 : XSpace 0)∈(P i).carrier := by
      obtain ⟨x,hx⟩ := hne i
      rwa [Subsingleton.elim (0 : XSpace 0) x]
    have Hd (i : I) : (P i).dim=0 := Module.finrank_zero_of_subsingleton
    have he (i : I) : indicator (P i).carrier (0 : XSpace 0)=1 := ite_eq_left (Hm i)
    simpa only [Hd,pow_zero,mul_one,he] using H 0
  | succ n ih =>
    let s (i : I) : ℚ := if axisZero n∈(P i).direction then -1 else 1
    have Htail (y : XSpace n) :
        ∑ i,(c i*s i)*indicator (P i).project.carrier y = 0 := by
      choose Q hQ he using fun i=>finite_open_chart_fiber (P i) y
      have E (t : ℝ) : ∑ i,c i*indicator (Q i).carrier t = 0 := by
        simpa only [hQ,eulerFiber,indicator,mem_ofPred_eq] using H (Fin.cons t y)
      have EU := open_line_euler_relation _ c E
      simpa only [he,←mul_assoc] using EU
    have hn' (i : I) : (P i).project.carrier.Nonempty := by
      obtain ⟨x,hx⟩ := hne i
      rw [project_carrier]
      exact ⟨_,x,hx,rfl⟩
    have H' := ih (fun i=>(P i).project) hn' _ Htail
    convert H' using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [dim_project,pow_add]
    by_cases hz : axisZero n∈(P i).direction <;> simp [s,hz]

#print axioms finite_open_chart_fiber
#print axioms open_chart_euler_relation
end KiwiLean.Speyer.Structure.Cells
