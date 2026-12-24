import KiwiLean.R412.TransportBound

/-!
# R412: actual star words and order-free search

The caller supplies the visible projected star data, local side
checks and the hidden geometric transport certificate. No
full-chart metric, chart count, shared-start, signed-profile or
LP-oracle hypothesis is needed. The precision and the adaptive
test bound apply to every implementing plan. The existence of
a basic optimum is not a bit-time implementation of an LP solver.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive Bump

variable {X I B L E Y : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  [Fintype E] [Fintype I] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {N M k r : ℕ} {S : Sheet X I B L E N} {b : ℝ} {aux : X → Prop}
  {F : Interpolation S.graph Y} {T : Host Y E} (V : StarPlan S.atlas E)

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem schedule (he : S.parts = V.parts) (hg : V.GateEnds) (hu : V.AuxEnds aux)
    (hl : V.LocalSides) (hc : ∀ x y, ∃ p, S.atlas.path x y p)
    (hb : (allowance (Fintype.card E) (Fintype.card L) : ℝ) ≤ b)
    (hend : (S.scale N:ℝ) = 1) (hn : N+1 ≤ M) (hsize : b ≤ M)
    (hrad : ∀ j < N, (S.scale j:ℝ) = Parameters.radix M * S.scale (j+1)) :
    S.Schedule aux b M :=
  ⟨V.discipline he hg hu hl hc hb,V.realizes he,hend,hn,hsize,hrad⟩

theorem transport_search (he : S.parts = V.parts) (hg : V.GateEnds) (hu : V.AuxEnds aux)
    (hl : V.LocalSides) (hc : ∀ x y, ∃ p, S.atlas.path x y p)
    (hb : (allowance (Fintype.card E) (Fintype.card L) : ℝ) ≤ b)
    (hend : (S.scale N:ℝ) = 1) (hcount : N+1 ≤ 4096*k) (hsize : b ≤ (4096*k:ℕ))
    (hrad : ∀ j < N, (S.scale j:ℝ) = Parameters.radix (4096*k) * S.scale (j+1))
    (H : S.Data F b) (U : S.Transport F T) (x : X) (hk : 1 ≤ k)
    (hn : 2*Fintype.card X ≤ 2^k) (ha : S.labels.labels.card ≤ 2^r) (hL : S.den ≤ 2^r)
    (hK : Short r S.K) (hs : ∀ j ≤ N, Short r (S.scale j)) (hb' : b+1 ≤ (2:ℝ)^r) :
    let P := S.matrix S.indices
    let a := cutBound N (Fintype.card X)
    (∃ p : Point S.size → History X (4096*k), S.Implements S.indices aux b p) ∧
    ∃ lp : Point S.size → Point S.size,
      LinearOracle P.feasible lp ∧ (∀ c, P.basic (lp c)) ∧
      ∀ p : Point S.size → History X (4096*k), S.Implements S.indices aux b p →
      ∃ (z : Point S.size) (C : Clock X I (4096*k) N S.size),
        Adaptive.search lp (Clock.attempt N (S.coor S.indices) univ.toList
          (fun _ : Unit => p) (fun _ _ _ => ())) a (outer S.size a) () (lp (fun _ => 0))
            = some ((),z) ∧
        P.feasible z ∧ Precision z (solutionBits S.size (S.height S.size) (Tests.blockBits r) a) ∧
        S.Output S.indices aux b z C ∧ C.Complete (p z) ∧
        (∀ x y, pdist ((p z).previous 0) x y = 0) ∧ C.Passing (p z) ∧
        ∀ j ≤ N, ∀ u v, pdist (C.delta (p z) j) u v < C.u j → C.base j u v < 1/4 := by
  intro P a
  let _ : Nonempty X := ⟨x⟩
  have A := V.schedule he hg hu hl hc hb hend hcount hsize hrad
  have hp := S.short S.indices ha hL hK hs (A.charts.local_size hb')
  obtain ⟨w,hw,hbase⟩ := U.witness H
  obtain ⟨lp,ho,hle,hr⟩ := Clock.exact_clock_search (S := Unit) (I := I) (M := 4096*k)
    (vertices := univ.toList) (S.boxed S.indices) hp hbase hw S.size_pos
  refine ⟨A.plan H S.indices x hk hn,lp,ho,hle,fun p hp' => ?_⟩
  obtain ⟨t,z,C',hsearch,hz,hprec,hc',_,he',_,_,_,hpass⟩ :=
    hr (fun _ => p) (hp'.valid Unit) (fun _ _ _ => ()) ()
  obtain ⟨C,hout,hcomplete,h0⟩ := hp' z hz
  have ht : C.Passing (p z) := by
    intro q hq
    have hh := hpass q hq
    rw [hc',he'] at hh
    rw [hout.coor,hout.values]
    exact hh
  rw [S.rows_card] at hprec
  exact ⟨z,C,hsearch,hz,hprec,hout,hcomplete,h0,ht,
    fun _ hj _ _ hu => Clock.global_small_ball hout.input hcomplete ht hj hu⟩

end KiwiLean.R412.StarPlan
