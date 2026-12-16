import KiwiLean.R412.ClockConstruction

/-!
# R412: the adaptive search produces a clock satisfying (L12)

The result applies to *any* adaptive sequence of valid partition
choices. There are exactly (N+1)n² prescribed probes per attempt,
including repetitions. Only the finite base LP and its geometric
witness are used as external data. The rational LP routine is an
oracle, not a proved bit-time implementation of linear programming.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters Shifts Adaptive

variable {X I S Y ι : Type*} [Fintype X] [DecidableEq X] {M N m : ℕ}
  {P : Point m → Prop} {d : Coordinates X m} {vertices : List X}

/-- The assumptions on the base LP, independently of any tests or
partitions. A feasible solution supplies the local signed profiles,
blocked sets and diameter budgets of the clock. -/
def Supplies (I : Type*) (M N : ℕ) (P : Point m → Prop) (d : Coordinates X m)
    (vertices : List X) : Prop :=
  ∀ z, P z → ∃ C : Clock X I M N m, C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input

def ValidPlan (I : Type*) (N : ℕ) (P : Point m → Prop) (d : Coordinates X m)
    (vertices : List X) (plan : S → Point m → History X M) : Prop :=
  ∀ s z, P z → ∃ C : Clock X I M N m, C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧
    C.Complete (plan s z) ∧ ∀ x y, pdist ((plan s z).previous 0) x y = 0

@[instance_reducible] def initial (X : Type*) : PseudoMetricSpace X where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by simp

theorem Supplies.exists_plan {k : ℕ} (H : Supplies I (4096*k) N P d vertices)
    (x : X) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ plan : S → Point m → History X (4096*k), ValidPlan I N P d vertices plan := by
  have he (z : Point m) : ∃ W, P z → ∃ C : Clock X I (4096*k) N m,
      C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete W ∧
        ∀ x y, pdist (W.previous 0) x y = 0 := by
    by_cases hz : P z
    · obtain ⟨C,hd,hv,hz',hc⟩ := H z hz
      obtain ⟨W,hw,hi⟩ := hc.build x (initial X) hk hn
      exact ⟨W,fun _ => ⟨C,hd,hv,hz',hc,hw,fun _ _ => by rw [hi]; rfl⟩⟩
    · let T : Tower X (4096*k) := ⟨x,fun _ _ _ => x,fun _ _ => ⟨0,by omega⟩⟩
      exact ⟨⟨T,fun _ => ⟨fun _ _ => x,fun _ _ _ => x⟩,fun _ => initial X⟩,fun h => (hz h).elim⟩
  choose w hw using he
  exact ⟨fun _ => w,fun _ => hw⟩

variable [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}
  {lp : Point m → Point m} {plan : S → Point m → History X M}

def attempt (N : ℕ) (d : Coordinates X m) (vertices : List X)
    (plan : S → Point m → History X M) (next : S → Point m → Probe X N → S) :=
  d.scan vertices (fun s z => probes (N := N) (plan s z)) next

theorem ValidPlan.clock_search [Finite ι] (hg : ValidPlan I N P d vertices plan)
    (a : ι → Point m) (r : ι → ℚ) (base : ∀ z, (∀ i, dot (a i) z ≤ r i) → P z)
    (hbase : ∀ i, evaluate (a i) w ≤ r i) (hw : d.Witness w scales f N)
    (H : LinearOracle P lp) (hm : 0 < m) {L : ℕ} (hL : 0 < L)
    (hlp : ∀ c, Encoded (lp c) L) (next : S → Point m → Probe X N → S) (s : S) :
    let A := cutBound N (Fintype.card X)
    ∃ t z, ∃ C : Clock X I M N m,
      search lp (attempt N d vertices plan next) A (outer m A) s (lp (fun _ => 0)) = some (t,z) ∧
      P z ∧ Encoded z (L*(L*denominator m A)^(outer m A * inner m A)) ∧
      C.coor = d ∧ C.values = z ∧ C.Input ∧ C.Complete (plan t z) ∧
      (∀ x y, pdist ((plan t z).previous 0) x y = 0) ∧
      ∀ j ≤ N, ∀ x y, pdist (C.delta (plan t z) j) x y < C.u j →
        (z (d.base j x y) : ℝ) < 1/4 := by
  intro A
  have hdata (z : Point m) (hz : P z) : PathData d vertices N z := by
    obtain ⟨C,hd,hv,he,_⟩ := hg s z hz
    rw [← hd,← hv,← he]
    exact C.data
  obtain ⟨t,z,hs,hz,henc,hpass⟩ := Coordinates.probe_search_encoded a r base hbase hw
    (hdata _ (H.feasible (fun _ => 0))).complete (fun z hz => (hdata z hz).positive) H hm hL hlp
    (fun s z => probes (N := N) (plan s z)) next s
  obtain ⟨C,hd,_,he,hc,hW,h0⟩ := hg t z hz
  have hp : C.Passing (plan t z) := by
    intro q hq
    rw [hd,he]
    exact hpass q hq
  refine ⟨t,z,C,hs,hz,henc,hd,he,hc,hW,h0,fun j hj x y hy => ?_⟩
  have hh := global_small_ball hc hW hp hj hy
  rwa [Clock.base,he,hd] at hh

end KiwiLean.R412.Bump.Clock
