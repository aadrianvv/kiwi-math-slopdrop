import KiwiLean.R412.SheetLayer
import KiwiLean.R412.SheetWitness

/-!
# R412: the clock attached to a feasible point of the exact matrix

Retain the actual arrays and the suppression data at the output.
In particular the later density argument can read off the same
two nets and chart choices used by the search.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X] {N m M : ℕ}
  {b : ℝ} {aux : X → Prop} (S : Sheet X I B L E N)

structure Schedule (aux : X → Prop) (b : ℝ) (M : ℕ) : Prop where
  charts : S.Discipline aux b
  realizes : S.Realizes
  stop : (S.scale N:ℝ) = 1
  count : N+1 ≤ M
  size : b ≤ M
  radix_eq : ∀ j < N, (S.scale j:ℝ) = radix M * S.scale (j+1)

abbrev Layer (J : S.Columns ↪ Fin m) (aux : X → Prop) (b : ℝ) (M : ℕ) (y : Point m)
    (j : Fin (N+1)) :=
  ChartLayer S.atlas S.steps S.D b S.K aux S.support S.labels
    (S.scale j) M ((S.coor J).σ (fun i => (y i:ℝ)) j)

structure Output (J : S.Columns ↪ Fin m) (aux : X → Prop) (b : ℝ)
    (y : Point m) (C : Clock X I M N m) : Prop where
  coor : C.coor = S.coor J
  vertices : C.vertices = univ.toList
  values : C.values = y
  labels : C.labels = S.labels
  K_eq : C.K = S.K
  b_eq : C.b = b
  scales : C.s = fun j => (S.scale j:ℝ)
  input : C.Input
  volume : C.Volume S.z
  layers : ∀ j : Fin (N+1), ∃ V : S.Layer J aux b M y j,
    V.Controls (C.profile j) ∧ C.blocked j = V.table.mask (lam M b) ∧
    V.table.parts = S.parts ∧
    ∀ e, pdist (V.chain e).metric = Ruler.distAt (S.axes J j e) (fun i => (y i:ℝ)) ∧
      (V.chain e).raw.value = Ruler.scalarAt (S.axes J j e) (fun i => (y i:ℝ))

variable {S} {Y : Type*} [MetricSpace Y] [Fintype E] {F : Interpolation S.graph Y}
  {J : S.Columns ↪ Fin m} {y : Point m}

theorem Schedule.prepare (A : S.Schedule aux b M) (H : S.Data F b)
    (hy : (S.matrix J).feasible y) : ∃ C : Clock X I M N m, S.Output J aux b y C := by
  have hv := S.feasible J hy
  have hm := lt_of_lt_of_le (Nat.succ_pos _) A.count
  choose V hV using fun j : Fin (N+1) =>
    hv.layer A.charts A.realizes H.hb H.hk hm j
      (zero_lt_one.trans_le (H.scales j (Nat.le_of_lt_succ j.isLt)))
  have hn : (Fintype.card X:ℝ) ≤ (S.scale 0:ℝ) :=
    le_trans (by exact_mod_cast (show Fintype.card X ≤ Fintype.card X ^ 2 by
      nlinarith)) H.large
  let R : Frame X I B L E M N m := ⟨S.graph,S.atlas,aux,S.support,S.steps,S.D,
    S.labels,S.z,S.coor J,univ.toList,S.K,b,(fun i => S.scale i),by simp,
    H.anchor,F.point_mass H.hb H.hk H.window H.anchor,hn,A.stop,A.count,A.size,A.radix_eq⟩
  let W : ∀ j, j ≤ N → R.layer y j := fun j hj => V ⟨j,Nat.lt_succ_of_le hj⟩
  have hR : R.Feasible y := ⟨hv.main,fun j hj => ⟨W j hj⟩⟩
  obtain ⟨C,hc,hx,he,hl,hk,hb,hs,hi,ho,hw⟩ := hR.assemble W
  refine ⟨C,hc,hx,he,hl,hk,hb,hs,hi,ho,fun j => ?_⟩
  have hp := hw j (Nat.le_of_lt_succ j.isLt)
  refine ⟨V j,hp.1,hp.2,(hV j).2,fun e => ?_⟩
  rw [(hV j).1]
  exact ⟨rfl,rfl⟩

end KiwiLean.R412.Adaptive.Sheet
