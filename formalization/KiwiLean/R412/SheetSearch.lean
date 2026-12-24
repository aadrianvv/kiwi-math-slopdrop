import KiwiLean.R412.SheetSize
import KiwiLean.R412.SheetPlan
import KiwiLean.R412.SearchBits

/-!
# R412: the exact matrix through adaptive search and clock testing

Use the canonical column enumeration of the coupled matrix.
The passing point has the stated polynomial bit precision, the
actual output layers of this matrix, and the global small-ball
bound. This existence theorem does not implement a polynomial-time
LP routine, compute the geometric lift, or prove the final layout
approximation.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Bump

variable {X I B L E Y : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  [Fintype E] [Fintype I] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {N k r : ℕ} {S : Sheet X I B L E N} {b : ℝ} {aux : X → Prop}
  {F : Interpolation S.graph Y} {T : Host Y E}

theorem Schedule.search (A : S.Schedule aux b (4096*k)) (H : S.Data F b)
    (U : S.Lift F T) (x : X) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (ha : S.labels.labels.card ≤ 2^r) (hL : S.den ≤ 2^r)
    (hK : Short r S.K) (hs : ∀ j ≤ N, Short r (S.scale j)) (hb : b+1 ≤ (2:ℝ)^r) :
    let P := S.matrix S.indices
    let a := cutBound N (Fintype.card X)
    ∃ (lp : Point S.size → Point S.size) (plan : Point S.size → History X (4096*k)),
      LinearOracle P.feasible lp ∧ (∀ c, P.basic (lp c)) ∧ S.Implements S.indices aux b plan ∧
      ∃ (z : Point S.size) (C : Clock X I (4096*k) N S.size),
        Adaptive.search lp (Clock.attempt N (S.coor S.indices) univ.toList
          (fun _ : Unit => plan) (fun _ _ _ => ())) a (outer S.size a) () (lp (fun _ => 0))
            = some ((),z) ∧
        P.feasible z ∧ Precision z (solutionBits S.size (S.height S.size) (Tests.blockBits r) a) ∧
        S.Output S.indices aux b z C ∧ C.Complete (plan z) ∧
        (∀ x y, pdist ((plan z).previous 0) x y = 0) ∧ C.Passing (plan z) ∧
        ∀ j ≤ N, ∀ u v, pdist (C.delta (plan z) j) u v < C.u j → C.base j u v < 1/4 := by
  intro P a
  let _ : Nonempty X := ⟨x⟩
  have hp := S.short S.indices ha hL hK hs (A.charts.local_size hb)
  obtain ⟨w,hw,hbase,_⟩ := U.witness H S.indices
  obtain ⟨p,hp'⟩ := A.plan H S.indices x hk hn
  obtain ⟨lp,ho,hl,hr⟩ := Clock.exact_clock_search (S := Unit) (I := I) (M := 4096*k)
    (vertices := univ.toList) (S.boxed S.indices) hp hbase hw S.size_pos
  obtain ⟨t,z,C',hsearch,hz,hprec,hc,_,he,_,_,_,hpass⟩ :=
    hr (fun _ => p) (hp'.valid Unit) (fun _ _ _ => ()) ()
  obtain ⟨C,hout,hcomplete,h0⟩ := hp' z hz
  have ht : C.Passing (p z) := by
    intro q hq
    have hh := hpass q hq
    rw [hc,he] at hh
    rw [hout.coor,hout.values]
    exact hh
  rw [S.rows_card] at hprec
  exact ⟨lp,p,ho,hl,hp',z,C,hsearch,hz,hprec,hout,hcomplete,h0,ht,
    fun _ hj _ _ hu => Clock.global_small_ball hout.input hcomplete ht hj hu⟩

end KiwiLean.R412.Adaptive.Sheet
