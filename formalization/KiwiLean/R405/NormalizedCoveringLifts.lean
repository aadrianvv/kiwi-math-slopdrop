import KiwiLean.R405.DeckCentralizer
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Lifting

/-! # Actual normalized lifts of recurrent maps converge to the identity
The missing modulus of convergence of covering lifts follows from the covering
homotopy theorem, not from local uniform choice of one sheet along all deck
translates. Put the convergent sequence and its limit in one compact parameter
space. Continue the marked lift along any path to obtain convergence at its
other endpoint, on the very same sequence for all endpoints.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped OnePoint unitInterval
noncomputable section

theorem based_covering_family_continuous {E X S:Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace S] [PathConnectedSpace E] {p:E→X} (hp:IsCoveringMap p)
    (J:S→E→E) (hJ:∀s,Continuous (J s)) (f:S→X→X)
    (base:Continuous (fun q:S×X => f q.1 q.2)) (eq:∀s x,p (J s x)=f s (p x))
    (o:E) (ho:Continuous (fun s => J s o)) (x:E) : Continuous (fun s => J s x) := by
  let γ := PathConnectedSpace.somePath o x
  let G := fun a:unitInterval × S => J a.2 (γ a.1)
  let H : C(unitInterval × S,X) := ⟨fun a => f a.2 (p (γ a.1)),
    base.comp (continuous_snd.prodMk (hp.continuous.comp (γ.continuous.comp continuous_fst)))⟩
  have C : Continuous G := hp.isLocalHomeomorph.continuous_lift hp.isSeparatedMap H
    (funext fun q => eq q.2 (γ q.1))
    (by simpa only [G,γ.source] using ho) (fun s => (hJ s).comp γ.continuous)
  have endv := C.comp (continuous_const.prodMk (continuous_id (X:=S)) : Continuous (fun s:S => ((1:unitInterval),s)))
  change Continuous (fun s:S => J s (γ 1)) at endv
  rwa [γ.target] at endv

theorem based_lifted_sequence_converges {E X:Type*} [TopologicalSpace E] [PathConnectedSpace E]
    [TopologicalSpace X] [LocallyCompactSpace X] {p:E→X} (hp:IsCoveringMap p)
    (f:ℕ→C(X,X)) (lim:Tendsto f atTop (𝓝 (ContinuousMap.id X)))
    (J:ℕ→C(E,E)) (hπ:∀n x,p (J n x)=f n (p x)) (o:E)
    (ho:Tendsto (fun n => J n o) atTop (𝓝 o)) : ∀x:E,Tendsto (fun n => J n x) atTop (𝓝 x) := by
  let S:=OnePoint ℕ
  let F : C(S,C(X,X)) := OnePoint.continuousMapMkDiscrete f (ContinuousMap.id X) (Nat.cofinite_eq_atTop ▸ lim)
  let L : S→C(E,E) := fun q => q.elim (ContinuousMap.id E) J
  have hl : Continuous (fun s:S => L s o) := by
    apply (OnePoint.continuous_iff_from_discrete _).mpr
    exact Nat.cofinite_eq_atTop ▸ ho
  have re (s:S) (x:E) : p (L s x)=F s (p x) := by
    cases s using OnePoint.rec with
    | infty => rfl
    | coe n => exact hπ n x
  intro x
  have hx := based_covering_family_continuous hp (fun s => L s) (fun s => (L s).continuous)
    (fun s => F s) (continuous_eval.comp (F.continuous.comp continuous_fst |>.prodMk continuous_snd)) re o hl x
  have H := (OnePoint.continuous_iff_from_discrete _).mp hx
  exact Nat.cofinite_eq_atTop ▸ H

/-- Produce the lifts, rather than assume a convergent basepoint choice of lifts.
Surjectivity is used only for the finitely many early terms outside the marked
sheet. -/
theorem actual_normalized_covering_lifts {E X:Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [TopologicalSpace X] [LocallyCompactSpace X] (p:E→X)
    (hp:IsCoveringMap p) (onto:Surjective p) (f:ℕ→C(X,X))
    (lim:Tendsto f atTop (𝓝 (ContinuousMap.id X))) (o:E) :
    ∃ J:ℕ→C(E,E),(∀n x,p (J n x)=f n (p x)) ∧ ∀ x,Tendsto (fun n => J n x) atTop (𝓝 x) := by
  classical
  have b : Tendsto (fun n => f n (p o)) atTop (𝓝 (p o)) :=
    (continuous_eval_const (p o)).continuousAt.tendsto.comp lim
  obtain ⟨e,he,hp'⟩:=hp.isLocalHomeomorph o
  have ht : p o ∈ e.target := hp' ▸ e.map_source he
  let v (n:ℕ) : E := if f n (p o)∈e.target then e.symm (f n (p o)) else (onto (f n (p o))).choose
  have eqv (n:ℕ) : p (v n)=f n (p o) := by
    by_cases h:f n (p o)∈e.target
    · rw [show v n=e.symm (f n (p o)) from ite_eq_left h,show p (e.symm (f n (p o)))=e (e.symm (f n (p o))) from congrFun hp' _]
      exact e.right_inv h
    · simp only [v,ite_eq_right h];exact (onto (f n (p o))).choose_spec
  have ev : (fun n => e.symm (f n (p o))) =ᶠ[atTop] v :=
    (b.eventually (e.open_target.mem_nhds ht)).mono fun n hn => (ite_eq_left hn).symm
  have hv : Tendsto v atTop (𝓝 o) := by
    have H := (e.symm.continuousAt ht).tendsto.comp b
    rw [show e.symm (p o)=o from hp' ▸ e.left_inv he] at H
    exact H.congr' ev
  let P : C(E,X) := ⟨p,hp.continuous⟩
  choose J H using fun n => (hp.existsUnique_continuousMap_lifts ((f n).comp P) o (v n) (eqv n)).exists
  have comm (n:ℕ) (x:E) : p (J n x)=f n (p x) := congrFun (H n).2 x
  refine ⟨J,comm,based_lifted_sequence_converges hp f lim J comm o ?_⟩
  exact hv.congr' (Eventually.of_forall fun n => (H n).1.symm)

#print axioms actual_normalized_covering_lifts
end
end KiwiLean.R405
