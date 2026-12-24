import KiwiLean.R400.FixedSchifferStationarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One anchored pole at a time is enough for common stationarity

The test functions (z-b)(z-c)/z isolate the weight at a on three
distinct marks. Their sums are controlled by mass, the direct moment,
and the conjugate reciprocal moment on active unit marks. Thus the
balanced probability weights are unique. It suffices to construct
a geometric Schiffer competitor for one critical location at a time,
rather than for sums simultaneously supported at several locations.
-/

namespace KiwiLean.R400.FixedSchifferAnchored

open Complex Set Metric Filter
open scoped Topology ComplexConjugate
open FixedSchifferStationarity FixedStationarityFields FixedActiveSeparation
open FixedMarkedFactorization FixedLocallyUnivalentMinimizer
noncomputable section

private theorem two_other_indices : ∀ i j : Fin 3, j≠i → j=i+1 ∨ j=i+2 := by decide
private theorem different_shift : ∀ i : Fin 3, i≠i+1 ∧ i≠i+2 := by decide

theorem balanced_active_weights_unique (z : Fin 3→ℂ) (distinct : Function.Injective z)
    {w u : Active z→ℝ} (mw : ∑ i, w i=1) (mu : ∑ i, u i=1)
    (bw : ∑ i : Active z, (w i:ℂ)*z i.1=0)
    (bu : ∑ i : Active z, (u i:ℂ)*z i.1=0) : w=u := by
  classical
  let d : Active z→ℂ := fun i => ((w i-u i:ℝ):ℂ)
  have noZero (i : Active z) : z i.1≠0 :=
    norm_pos_iff.mp (by rw [i.property]; norm_num)
  have massDiff : ∑ i, d i=0 := by
    change (∑ i : Active z, Complex.ofRealHom (w i-u i))=0
    rw [← map_sum,Finset.sum_sub_distrib,mw,mu,sub_self,map_zero]
  have balanceDiff : ∑ i : Active z, d i*z i.1=0 := by
    simp only [d,ofReal_sub,sub_mul,Finset.sum_sub_distrib,bw,bu,sub_self]
  have reciprocalDiff : ∑ i : Active z, d i/z i.1=0 := by
    calc
      ∑ i : Active z, d i/z i.1 = conj (∑ i : Active z, d i*z i.1) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [div_eq_mul_inv,inv_eq_conj i.property,map_mul]
        simp only [d,conj_ofReal]
      _=0 := by simp [balanceDiff]
  have isolate (b c : ℂ) :
      ∑ j : Active z, d j*((z j.1-b)*(z j.1-c)/z j.1)=0 := by
    calc
      _ = ∑ j : Active z, (d j*z j.1-(b+c)*d j+(b*c)*(d j/z j.1)) := by
        apply Finset.sum_congr rfl
        intro j _
        field_simp [noZero j]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          massDiff,reciprocalDiff,balanceDiff]
        ring
  funext i
  let B := z (i.1+1)
  let C := z (i.1+2)
  have first : z i.1-B≠0 := sub_ne_zero.mpr (fun eq => (different_shift i.1).1 (distinct eq))
  have second : z i.1-C≠0 := sub_ne_zero.mpr (fun eq => (different_shift i.1).2 (distinct eq))
  have single : ∑ j : Active z, d j*((z j.1-B)*(z j.1-C)/z j.1) =
      d i*((z i.1-B)*(z i.1-C)/z i.1) := by
    apply Finset.sum_eq_single i
    · intro j _ h
      have other : j.1≠i.1 := fun e => h (Subtype.ext e)
      rcases two_other_indices i.1 j.1 other with e | e
      · simp [B,e]
      · simp [C,e]
    · simp
  have out : d i*((z i.1-B)*(z i.1-C)/z i.1)=0 := single.symm.trans (isolate B C)
  have dz : d i=0 := (mul_eq_zero.mp out).resolve_right (div_ne_zero (mul_ne_zero first second) (noZero i))
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp dz)

/-- Only the chosen critical point may support a pole; retain its allowed
double-pole condition and include the ordinary disk fields. -/
def anchoredGenerators (R : ℝ) (f : ℂ→ℂ) (x : ℂ) : Set (ℂ→ℂ) :=
  {v | (∃ coeff : ℂ, v=diskField R coeff) ∨
    (∃ coeff : ℂ, v=poleField R coeff x) ∨
    (deriv (deriv f) x=0 ∧ ∃ coeff : ℂ, v=doublePoleField R coeff x)}

def anchoredSpan (R : ℝ) (f : ℂ→ℂ) (x : ℂ) : Submodule ℝ (ℂ→ℂ) :=
  Submodule.span ℝ (anchoredGenerators R f x)

def AnchorFeasible (R : ℝ) (f : ℂ→ℂ) (z : Fin 3→ℂ) (x : ℂ) : Prop :=
  ∀ v ∈ anchoredSpan R f x, ∃ p : ℝ → Fin 3 → ℂ,
    (∀ i, p 0 i=z i) ∧ (∀ i, HasDerivAt (fun t => p t i) (-(v (z i))) 0) ∧
    ∀ᶠ t in nhds (0:ℝ), ∃ g : ℂ→ℂ, MovingMarks R g (p t)

def OnePoleFeasible (R : ℝ) (f : ℂ→ℂ) (z : Fin 3→ℂ) : Prop :=
  ∀ x ∈ ball (0:ℂ) R, deriv f x=0 → AnchorFeasible R f z x

private theorem no_all_inward {R : ℝ} (large : 39<R) (minimum : NoBetterCompetitor R)
    {g : ℂ→ℂ} {z : Fin 3→ℂ} (valid : MovingMarks R g z) : ∃ i, 1≤‖z i‖ := by
  by_contra! inward
  exact minimum g (z 0) (z 1) (z 2)
    ⟨large,valid.analytic,(inward 0).le,(inward 1).le,(inward 2).le,
      (fun h => (by decide : (0:Fin 3) ≠ 1) (valid.distinct h)),
      (fun h => (by decide : (0:Fin 3) ≠ 2) (valid.distinct h)),
      (fun h => (by decide : (1:Fin 3) ≠ 2) (valid.distinct h)),
      valid.zeros,valid.ones,valid.simple 0,valid.simple 1,valid.simple 2⟩
    (inward 0) (inward 1) (inward 2)

theorem active_weights_at_anchor {R : ℝ} {f : ℂ→ℂ} {a b c x : ℂ}
    (marks : MarkedData R f a b c) (minimum : NoBetterCompetitor R)
    (xIn : x∈ball (0:ℂ) R) (xCrit : deriv f x=0)
    (feasible : AnchorFeasible R f (markTriple a b c) x) :
    let z := markTriple a b c
    ∃ w : Active z→ℝ, (∀ i, 0≤w i) ∧ (∑ i, w i=1) ∧
      (∑ i : Active z, (w i:ℂ)*z i.1=0) ∧
      Q (fun i : Active z => z i.1) w R x=0 ∧
      (deriv (deriv f) x=0 → deriv (Q (fun i : Active z => z i.1) w R) x=0) := by
  classical
  let z := markTriple a b c
  let S := (anchoredSpan R f x).map (radialLinear z)
  let allowed : (ℝ → Fin 3 → ℂ)→Prop := fun p =>
    ∀ᶠ t in nhds (0:ℝ), ∃ g : ℂ→ℂ, MovingMarks R g (p t)
  have inside (i : Fin 3) : ‖z i‖≤1 := by
    fin_cases i
    · exact marks.markA
    · exact marks.markB
    · exact marks.markC
  have noBetter (p : ℝ → Fin 3 → ℂ) (hp : allowed p) :
      ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ∃ i, 1≤‖p t i‖ := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨g,hg⟩ := ht
    exact no_all_inward marks.radius minimum hg
  have radial (d : Active z→ℝ) (hd : d∈S) :
      ∃ p, allowed p ∧ (∀ i, p 0 i=z i) ∧
      (∀ i, ContinuousAt (fun t => p t i) 0) ∧
      ∀ i : Active z, HasDerivAt (fun t => ‖p t i.1‖^2) (-2*d i) 0 := by
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hd
    obtain ⟨p,start,changeAt,hp⟩ := feasible v hv
    exact ⟨p,hp,start,fun i => (changeAt i).continuousAt,
      fun i => radial_square_deriv (start i.1) i.property (changeAt i.1)⟩
  obtain ⟨w,nn,mass,stationary⟩ := stationary_active_weights z inside S allowed noBetter radial
  have stat (v : ℂ→ℂ) (hv : v∈anchoredGenerators R f x) :
      ∑ i : Active z, w i*(v (z i.1)/z i.1).re=0 :=
    stationary (radialLinear z v) (Submodule.mem_map_of_mem (Submodule.subset_span hv))
  have large : 1<R := by linarith [marks.radius]
  have xNorm : ‖x‖<R := by simpa only [mem_ball,dist_zero_right] using xIn
  let q : Active z→ℂ := fun i => z i.1
  have unit (i : Active z) : ‖q i‖=1 := i.property
  have avoid (i : Active z) : x≠q i := by
    intro eq
    have nz (j : Fin 3) : deriv f (z j) ≠ 0 := by
      fin_cases j
      · exact marks.simpleA
      · exact marks.simpleB
      · exact marks.simpleC
    rw [eq] at xCrit
    exact nz i.1 xCrit
  refine ⟨w,nn,mass,disk_moment_of_stationarity q w unit large
    (fun coeff => stat _ (Or.inl ⟨coeff,rfl⟩)),
    Q_zero_of_pole_stationarity q w unit large xNorm
      (fun coeff => stat _ (Or.inr (Or.inl ⟨coeff,rfl⟩))),?_⟩
  intro multiple
  exact Q_deriv_zero_of_double_pole_stationarity q w unit large xNorm avoid
    (fun coeff => stat _ (Or.inr (Or.inr ⟨multiple,coeff,rfl⟩)))

theorem common_weights_of_one_pole_feasible {R : ℝ} {f : ℂ→ℂ} {a b c x : ℂ}
    (marks : MarkedData R f a b c) (minimum : NoBetterCompetitor R)
    (xIn : x∈ball (0:ℂ) R) (xCrit : deriv f x=0)
    (feasible : OnePoleFeasible R f (markTriple a b c)) :
    let z := markTriple a b c
    ∃ w : Active z→ℝ, (∀ i, 0≤w i) ∧ (∑ i, w i=1) ∧
      (∑ i : Active z, (w i:ℂ)*z i.1=0) ∧
      ∀ y∈ball (0:ℂ) R, deriv f y=0 →
        Q (fun i : Active z => z i.1) w R y=0 ∧
        (deriv (deriv f) y=0 → deriv (Q (fun i : Active z => z i.1) w R) y=0) := by
  classical
  obtain ⟨w,nn,mass,balance,_⟩ := active_weights_at_anchor marks minimum xIn xCrit (feasible x xIn xCrit)
  have inj : Function.Injective (markTriple a b c) := by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · exact (marks.ab eq).elim
    · exact (marks.ac eq).elim
    · exact (marks.ab eq.symm).elim
    · rfl
    · exact (marks.bc eq).elim
    · exact (marks.ac eq.symm).elim
    · exact (marks.bc eq.symm).elim
    · rfl
  refine ⟨w,nn,mass,balance,?_⟩
  intro y hy critic
  obtain ⟨u,_,umass,ubalance,stat⟩ :=
    active_weights_at_anchor marks minimum hy critic (feasible y hy critic)
  rw [balanced_active_weights_unique (markTriple a b c) inj mass umass balance ubalance]
  exact stat

end
end KiwiLean.R400.FixedSchifferAnchored
