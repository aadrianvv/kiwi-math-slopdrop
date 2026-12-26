import KiwiLean.R405.RationalDegreeNoninjective
import KiwiLean.R405.TrueFatouAutomorphism
import KiwiLean.R405.NormalizedCoveringLifts

/-! # Actual nonidentity of recurrent normalized lifts above a genuine component -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology
noncomputable section

/-- Identity on any nonempty open set would analytically propagate to the
entire ambient surface, and any positive iterate equal to the identity would
make the original function injective. -/
theorem every_positive_iterate_moves_open_point {Y:Type*} [TopologicalSpace Y] [T2Space Y]
    [PreconnectedSpace Y] (f:C(Y,Y)) (n:ℕ) (hn:0<n) (non:¬Injective f)
    (D:ComplexSources Y) (A:ComplexTargets Y)
    (h:HolomorphicReads D A (iterMap f n)) (hid:HolomorphicReads D A (ContinuousMap.id Y))
    {V:Set Y} (op:IsOpen V) (ne:V.Nonempty) : ∃y∈V,(iterMap f n) y≠y := by
  by_contra! all
  obtain ⟨a,ha⟩:=ne
  have eq : (iterMap f n:Y→Y) =ᶠ[𝓝 a] (ContinuousMap.id Y:Y→Y) :=
    by filter_upwards [op.mem_nhds ha] with y hy; exact all y hy
  have globe := charted_identity_of_germ (iterMap f n).continuous (ContinuousMap.id Y).continuous
    (fun _ e => local_pair_of_reads D A h hid e) eq
  apply non
  intro x y he
  cases n with
  | zero => omega
  | succ k =>
    have Hx := congrFun globe x
    have Hy := congrFun globe y
    change f^[k+1] x=x at Hx
    change f^[k+1] y=y at Hy
    rw [iterate_succ_apply,he] at Hx
    rw [iterate_succ_apply] at Hy
    exact Hx.symm.trans Hy

/-- Genuine nonidentity on the covering space follows even if the lift
chosen near the identity is unrelated to the originally chosen lifts. -/
theorem actual_lifts_move_on_a_tail {E Y:Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace E] [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    (f:C(Y,Y)) (D:ComplexSources Y) (A:ComplexTargets Y) (h:∀n,HolomorphicReads D A (iterMap f n))
    (non:¬Injective f) {V:Set Y} (op:IsOpen V) (ne:V.Nonempty) [LocallyCompactSpace V]
    (pres:MapsTo f V V) (p:E→V) (hp:IsCoveringMap p) (onto:Surjective p) (o:E) (m:ℕ→ℕ)
    (cof:Tendsto m atTop atTop)
    (rec:Tendsto (fun n => iterMap (retainedComponentMap f pres) (m n)) atTop (𝓝 (ContinuousMap.id V))) :
    ∃J:ℕ→C(E,E),(∀ n x,p (J n x)=(iterMap (retainedComponentMap f pres) (m n)) (p x)) ∧
      (∀x,Tendsto (fun n => J n x) atTop (𝓝 x)) ∧ ∀ᶠ n in atTop,∃z,J n z≠z := by
  obtain ⟨J,H,L⟩:=KiwiLean.R405.actual_normalized_covering_lifts p hp onto _ rec o
  refine ⟨J,H,L,?_⟩
  filter_upwards [cof.eventually_ge_atTop 1] with n hn
  obtain ⟨y,hy,hnon⟩:= every_positive_iterate_moves_open_point f (m n) hn non D A (h _) (h 0) op ne
  obtain ⟨x,hx⟩:=onto ⟨y,hy⟩
  refine ⟨x,?_⟩
  intro fix
  have ee:=congrArg Subtype.val (H n x)
  rw [fix,hx] at ee
  exact hnon (by change f^[m n] y=y; simpa only [retained_iterates_are_original] using ee.symm)

#print axioms actual_lifts_move_on_a_tail
end
end KiwiLean.R405.DynamicsCertificate
