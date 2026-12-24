import KiwiLean.R412.RationalPanel
import KiwiLean.R412.LocalAssignment

/-!
# R412: the private-slot guard on every realization of a panel

Static legality is only the cut presentation, the distinct global
edge names and a pair separated by the proposed edge. Neither the
truth of a guessed geometry nor separation of the actual active
points is assumed. The latter is enforced by an explicit extra
tag test at both vertices. Its redundancy on a true guess is a
separate theorem.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Perturbation.Exact.Name
open Shifts.Exact Tuples

variable {X E : Type*} (A : Name X E) (S : Signals X E)

structure Legal : Prop where
  inj : Function.Injective A.base
  shape : ∃ T : SplitTree A.V A.F, A.side = T.side ∧ A.u = T.u ∧ A.v = T.v
  sep : A.side A.g (A.leaf A.a) ≠ A.side A.g (A.leaf A.b)

def shield (aux : Finset X) (C : ℚ) (d : X → X → ℚ) (x : X) :=
  A.tag x && decide (∀ y ∈ S.forbidden (A.base A.g), ∃ u ∈ aux, d x u ≤ C*d x y)

variable {A} (H : A.Legal)

include H

theorem Legal.reprice (h : ∀ f, 0 ≤ (A.cuts S).cost f) :
    ∃ T : SplitTree A.V A.F, (A.cuts S).Models T := by
  obtain ⟨T,hs,hu,hv⟩ := H.shape
  exact ⟨{T with cost := fun f => (A.cuts S).cost f, nn := fun f => Rat.cast_nonneg.mpr (h f)},hs,hu,hv,fun _ => rfl⟩

theorem Legal.reinterpret : ∃ R : Reader X E A.F, (A.channels S).Models R := by
  classical
  let read (e : E) := if h : ∃ f, e = A.base f then some h.choose else none
  have hr (e : E) (f : A.F) : read e = some f ↔ e = A.base f := by
    unfold read
    split
    · next h =>
      rw [Option.some.injEq]
      exact ⟨fun eq => eq ▸ h.choose_spec,fun he => H.inj (h.choose_spec.symm.trans he)⟩
    next h =>
      exact ⟨fun hf => by contradiction,fun he => (h ⟨f,he⟩).elim⟩
  have hu (e : A.F) : |((A.channels S).sign e:ℝ)| = 1 := by
    simp [channels,sign,apply_ite]
  exact ⟨⟨read,A.base,hr,(A.channels S).forbidden,
    fun x e => (A.channels S).initial x e,fun e => (A.channels S).sign e,hu⟩,
    rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

omit H in
theorem shield_iff {d : X → X → ℚ} {D : PseudoMetricSpace X} (hd : Scores d D)
    (aux : Finset X) (C : ℚ) (x : X) :
    A.shield S aux C d x = true ↔ A.tag x = true ∧
      ∀ y ∈ S.forbidden (A.base A.g), ∃ u ∈ aux, pdist D x u ≤ C*pdist D x y := by
  rw [shield,Bool.and_eq_true,decide_eq_true_iff]
  apply and_congr Iff.rfl
  refine forall_congr' fun y => forall_congr' fun _ => exists_congr fun u => ?_
  rw [← hd,← hd]
  exact_mod_cast Iff.rfl

variable [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {l M k : ℕ}

def sharingSafe (A : Name X E) (aux : Finset X) (C : ℚ) (d : X → X → ℚ)
    (c : Paint X l M) (r : ℚ) :=
  (A.cuts S).sharing A.root A.leaf A.g A.a A.b ((A.channels S).scores d c (m := k))
    (A.shield S aux C d) r

theorem Legal.guaranteed {d : X → X → ℚ} {D : PseudoMetricSpace X} (hd : Scores d D)
    (W : Series D l M) (aux : Finset X) {C r : ℚ}
    (hc : 1 ≤ (C:ℝ)) (hr : 1 ≤ (r:ℝ)) (h : ∀ f, 0 ≤ (A.cuts S).cost f)
    (hk : 0 < k) (hm : ∀ x y, pdist D x y ≤ 2^l) :
    let R := fun σ x y => A.sharingSafe S aux C d W.color r (k := k) σ x y = true
    Clustered R ∧ StarTest (pdist D) aux ((M:ℝ)*C) r R := by
  intro R
  obtain ⟨T,hT⟩ := H.reprice S h
  obtain ⟨G,hG⟩ := H.reinterpret S
  let z := (W.array G).scores (m := k)
  let Y := {x | A.shield S aux C d x = true}
  have hs : T.side A.g (A.leaf A.a) ≠ T.side A.g (A.leaf A.b) := by
    rw [← hT.side]
    exact H.sep
  have he : R = T.sharing A.root A.leaf A.g A.a A.b z Y r :=
    funext fun σ => funext fun x => funext fun y => propext
      (hT.sharing_iff A.root A.leaf A.g A.a A.b r
        (Channels.Models.scores_eq W hG hd) (fun _ => Iff.rfl) hs σ x y)
  rw [he]
  refine ⟨T.clustered A.root A.leaf A.g A.a A.b z Y r,(W.array G).local_test T A.root A.leaf A.g A.a A.b Y
    hk hc (W.covers G hc hr hm A.g) hs ?_ (SplitTree.slot r)
    (SplitTree.slot_width (zero_lt_one.trans_le hr)) _
    (T.sharing_follows _ _ _ _ _ _ _ _ hs) ?_⟩
  · intro x hx _ _ _ y hy
    change y ∈ G.forbidden A.g at hy
    rw [← hG.forbidden] at hy
    exact ((shield_iff S hd aux C x).mp hx).2 y hy
  intro σ x y hxy
  exact ⟨hxy.1.1,hxy.2.1.1⟩

#print axioms Legal.guaranteed
end KiwiLean.R412.Perturbation.Exact.Name
