import KiwiLean.R412.ClockHistory

/-!
# R412: the global small-ball estimate (L12)

All centres on the actual prefix are controlled by the local
separation test. A single pinned starting point list suffices for
all endpoints, and only the passing tests of the finite scan enter.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters Threshold Adaptive

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m : ℕ} {C : Clock X I M N m}
  {W : History X M} {h j : ℕ} {x y : X}

omit [Fintype X] [DecidableEq X] in
theorem Input.radix_pos (H : C.Input) : 0 < C.K*radix M := by
  have hm := H.hm
  have hk := H.hk
  unfold radix
  positivity

theorem Input.local (H : C.Input) (HW : C.Complete W) (hh : h ≤ N) {t : Cell X M}
    (hx : W.tower.Cushioned W.previous C.u h t x)
    (hy : pdist (C.delta W h) x y < C.u h) :
    pdist ((C.level W h).path t) x y < alpha M := by
  apply Level.path_small W.tower.fallback (H.scales hh) (HW.valid _ hh) H.radix_pos
    (H.payable W hh) hx.2 _ hy
  intro w hw hfar
  exact H.suppression _ hh w hw _ (hfar.trans (C.data.path_base _ hh _ _))

theorem Input.near_list (H : C.Input) (HW : C.Complete W) (hj : j ≤ N)
    (hy : pdist (C.delta W j) x y < C.u j) (hh : h ≤ j) :
    let a := W.tower.centres j (W.tower.select j x) y
    pdist (C.data.path a h) x (a h) < alpha M := by
  intro a
  let t := W.tower.select j x
  have F := H.flow HW
  have hc := F.top hj x
  have he := H.local HW (hh.trans hj) (F.padded hj hc hh) (F.near_centre hj hc.1 hy hh)
  exact lt_of_eq_of_lt (C.data.path_prefix (hh.trans hj)
    (W.tower.centres_prefix t y W.tower.fallback hh) x (a h)).symm he

def Passing (C : Clock X I M N m) (W : History X M) : Prop :=
  ∀ q ∈ probes (N := N) W, C.coor.passes q C.values

theorem global_small_ball (H : C.Input) (HW : C.Complete W) (hp : C.Passing W)
    (hj : j ≤ N) (hy : pdist (C.delta W j) x y < C.u j) :
    C.base j x y < 1/4 := by
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hh := C.data.small_test (hp _ (mem_probes W i x y))
    (slack H.hm (Nat.succ_le_succ hj |>.trans H.count)) (fun _ hh => H.near_list HW hj hy hh)
  change C.base j x (W.tower.centres j (W.tower.select j x) y j) < 1/4 at hh
  rwa [Tower.centres_top] at hh

theorem graph_step (H : C.Input) (HW : C.Complete W)
    (hinit : pdist (W.previous 0) x y ≤ 1)
    (hprof : ∀ i ≤ N, pdist (C.profile i) x y ≤ 1)
    (hbase : ∀ i ≤ N, C.base i x y ≤ 1/C.s i)
    (hj : j ≤ N) : pdist (C.delta W j) x y ≤ 1 := by
  have step (i : ℕ) (hi : i ≤ N) (hprev : pdist (W.previous i) x y ≤ 1) :
      pdist (C.delta W i) x y ≤ 1 :=
    (C.level W i).graph_step (W.colors i) C.labels W.tower.fallback (H.scales hi).theta_pos.le
      (H.hs i hi) _ hprev (hprof i hi) (fun _ => (C.data.path_base _ hi x y).trans (hbase i hi))
  induction j with
  | zero => exact step 0 hj hinit
  | succ j ih =>
    apply step _ hj
    rw [HW.next j hj]
    exact ih (by omega)

end KiwiLean.R412.Bump.Clock
