import KiwiLean.Wave59_7TreeMetric
import KiwiLean.Wave59_7Sweep
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! Wave 59.7. Execute a complete root sweep, omit one root neighbor in
the second sweep, and recover its distance from the remaining answers.
The numerical-diameter companion is restricted to the depth-two family. -/
namespace KiwiLean.Wave59_7Sweep
open SimpleGraph Finset

def batch {V O} : {k : ℕ} → (Fin k → Query V) → ((Fin k → ℕ) → O) → Plan V O k
  | 0, _, out => .done (out Fin.elim0)
  | k+1, qs, out => .ask (qs 0) fun ans =>
      batch (fun j : Fin k => qs j.succ) (fun rest => out (Fin.cons ans rest))

theorem batch_run {V O} (read : Query V → ℕ) (qs : Fin k → Query V)
    (out : (Fin k → ℕ) → O) : (batch qs out).run read = out (fun j => read (qs j)) := by
  induction k with
  | zero => exact congrArg out (Subsingleton.elim _ _)
  | succ k ih =>
    simp only [batch,Plan.run,ih]
    congr 1
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem omit_neighbor {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    {G : SimpleGraph V} (h : G.IsTree) (u v : V) (hv : ∀ t, G.dist u t ≤ G.dist u v) :
    u ≠ v ∧ ∃ b, b ≠ v ∧ G.Adj u b := by
  classical
  have two : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,ht⟩ := exists_ne u
  have pos := h.connected.pos_dist_of_ne ht.symm
  have huv : u ≠ v := by
    rintro rfl
    have := hv t
    simp only [dist_self] at this
    omega
  refine ⟨huv, ?_⟩
  obtain ⟨w,⟨hw,_⟩,_⟩ := closer_unique h huv
  by_cases ne : w = v
  · subst w
    have small := dist_eq_one_iff_adj.mpr hw
    let s := ((univ : Finset V).erase u).erase v
    have cs : s.card = Fintype.card V - 2 := by
      simp [s,card_erase_of_mem,huv.symm]; omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have hbu : b ≠ u ∧ b ≠ v := by simpa [s,and_comm] using hb
    have lb := h.connected.pos_dist_of_ne hbu.1.symm
    have ub := hv b
    exact ⟨b,hbu.2,dist_eq_one_iff_adj.mp (by omega)⟩
  · exact ⟨w,ne,hw⟩

open Classical in
private theorem recovered {V : Type*} {G : SimpleGraph V} (ht : G.IsTree)
    {u v b : V} (huv : u ≠ v) (hb : G.Adj u b) (data : V → ℕ)
    (hd : ∀ t, t ≠ b → data t = G.dist t v) :
    (if ∃ t, t ≠ b ∧ G.dist u t = 1 ∧ data t + 1 = G.dist u v
      then G.dist u v + 1 else G.dist u v - 1) = G.dist b v := by
  classical
  obtain ⟨w,⟨hw,hw'⟩,uniq⟩ := closer_unique ht huv
  have hstep := ht.dist_eq_dist_add_one_of_adj v hb
  rw [G.dist_comm (u := v) (v := u), G.dist_comm (u := v) (v := b)] at hstep
  split_ifs with he
  · obtain ⟨t,htb,ht,hh⟩ := he
    rw [hd t htb] at hh
    have htw := uniq t ⟨dist_eq_one_iff_adj.mp ht,hh.symm⟩
    by_cases h : G.dist u v = G.dist b v + 1
    · exact False.elim (htb (htw.trans (uniq b ⟨hb,h⟩).symm))
    · omega
  · have eq : w = b := by
      by_contra hn
      exact he ⟨w,hn,dist_eq_one_iff_adj.mpr hw,by rw [hd w hn,hw']⟩
    subst w
    omega

noncomputable def far {V : Type*} [Fintype V] [Nonempty V] (f : V → ℕ) : V :=
  Classical.choose (univ.exists_max_image f univ_nonempty)

private theorem far_spec {V : Type*} [Fintype V] [Nonempty V] (f : V → ℕ) (t : V) :
    f t ≤ f (far f) := (Classical.choose_spec (univ.exists_max_image f univ_nonempty)).2 t (mem_univ _)

/-- The first sweep supplies all distances from u. On every such transcript,
a single deterministic strategy uses at most card V - 3 further queries. -/
theorem sweep_upper {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (u : V) :
    ∃ after : (V → ℕ) → Plan V (Query V) (Fintype.card V - 3),
      ∀ G : SimpleGraph V, G.IsTree →
        IsDiametral G ((after (G.dist u)).run (fun q => G.dist q.1 q.2)) := by
  classical
  let _ : Nonempty V := ⟨u⟩
  suffices each : ∀ d : V → ℕ, ∃ s : Plan V (Query V) (Fintype.card V - 3),
      ∀ G : SimpleGraph V, G.IsTree → G.dist u = d → IsDiametral G (s.run (fun q => G.dist q.1 q.2)) by
    exact ⟨fun d => Classical.choose (each d), fun G ht => Classical.choose_spec (each _) G ht rfl⟩
  intro d
  by_cases valid : ∃ H : SimpleGraph V, H.IsTree ∧ H.dist u = d
  · obtain ⟨H,hH,rfl⟩ := valid
    let d := H.dist u
    let v := far d
    obtain ⟨huv,b,hbv,hb⟩ := omit_neighbor hn hH u v (far_spec d)
    let rest := (((univ : Finset V).erase u).erase v).erase b
    have hbu := hb.ne.symm
    have hcard : Fintype.card rest = Fintype.card V - 3 := by
      rw [Fintype.card_coe]
      simp [rest,card_erase_of_mem,hbu,hbv,huv.symm]; omega
    let e := Fintype.equivFinOfCardEq hcard
    let raw (ans : Fin (Fintype.card V - 3) → ℕ) (t : V) :=
      if h : t ∈ rest then ans (e ⟨t,h⟩) else if t = u then d v else 0
    let full (ans : Fin (Fintype.card V - 3) → ℕ) (t : V) :=
      if t = b then
        if ∃ j, j ≠ b ∧ d j = 1 ∧ raw ans j + 1 = d v then d v + 1 else d v - 1
      else raw ans t
    let qs (i : Fin (Fintype.card V - 3)) : Query V := ((e.symm i).val,v)
    refine ⟨batch qs (fun ans => (v,far (full ans))), ?_⟩
    intro G ht he
    let ans i := G.dist (qs i).1 (qs i).2
    have raw_ok (t : V) (htb : t ≠ b) : raw ans t = G.dist t v := by
      by_cases hm : t ∈ rest
      · simp [raw,hm,ans,qs]
      · have : t = u ∨ t = v := by
          simp [rest,htb] at hm
          tauto
        rcases this with rfl | rfl <;> simp [raw,hm,d,he,huv.symm]
    have ok (t : V) : full ans t = G.dist t v := by
      by_cases eq : t = b
      · subst t
        have hgb : G.Adj u b := dist_eq_one_iff_adj.mp (by rw [show G.dist u b = H.dist u b from congrFun he b]; exact dist_eq_one_iff_adj.mpr hb)
        simpa [full,d,← he] using recovered ht huv hgb (raw ans) raw_ok
      · simpa [full,eq] using raw_ok t eq
    rw [batch_run]
    change IsDiametral G (v, far (full ans))
    intro x y
    apply farthest_pair ht u v _ _ _ x y
    · simpa [v,d,← he] using far_spec d
    · intro t
      have hh := far_spec (full ans) t
      rw [ok,ok] at hh
      change G.dist v t ≤ G.dist v (far (full ans))
      rwa [G.dist_comm (u := v) (v := t),G.dist_comm (u := v) (v := far (full ans))]
  · exact ⟨.done (u,u), fun G h he => False.elim (valid ⟨G,h,he⟩)⟩

private def mapPlan {V W O P : Type*} (e : V → W) (out : O → P) :
    Plan V O k → Plan W P k
  | .done p => .done (out p)
  | .ask q next => .ask (e q.1,e q.2) (fun d => mapPlan e out (next d))

private theorem run_map {V W O P : Type*} (e : V → W) (out : O → P) (s : Plan V O k)
    (read : Query W → ℕ) : (mapPlan e out s).run read =
      out (s.run (fun q => read (e q.1,e q.2))) := by
  induction s with
  | done => rfl
  | ask _ _ ih => exact ih _

private def weaken {V O : Type*} : Plan V O k → Plan V O (k+1)
  | .done p => .done p
  | .ask q next => .ask q (fun d => weaken (next d))

private theorem run_weaken {V O : Type*} (s : Plan V O k) (read : Query V → ℕ) :
    (weaken s).run read = s.run read := by
  induction s with
  | done => rfl
  | ask _ _ ih => exact ih _

/-- Exact deterministic post-sweep budget, for every chosen root and every
finite label type of cardinality at least four. The complete first sweep costs
card V - 1, giving total (card V - 1) + (card V - 3) = 2 * card V - 4. -/
theorem complete_initial_sweep {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V)
    (u : V) (k : ℕ) :
    (∃ after : (V → ℕ) → Plan V (Query V) k, ∀ G : SimpleGraph V, G.IsTree →
      IsDiametral G ((after (G.dist u)).run (fun q => G.dist q.1 q.2))) ↔
      Fintype.card V - 3 ≤ k := by
  classical
  constructor
  · rintro ⟨after,correct⟩
    by_contra! hk
    let r := Fintype.card V - 3
    have hc : Fintype.card V = Fintype.card (Vertex r) := by simp [Vertex,r]; omega
    let f := Fintype.equivOfCardEq hc
    let e := f.trans (Equiv.swap (f u) (none : Vertex r))
    have eu : e u = none := by simp [e]
    let after' (d : Vertex r → ℕ) :=
      mapPlan e (fun q : Query V => (e q.1,e q.2)) (after (fun v => d (e v)))
    obtain ⟨G,ht,bad⟩ := sweep_lower hk after'
    let H := G.comap e
    let iso : H ≃g G := Iso.comap e G
    have hH : H.IsTree := ⟨iso.connected_iff.mpr ht.connected,ht.isAcyclic.of_comap e.toEmbedding⟩
    have ds (x y : V) : H.dist x y = G.dist (e x) (e y) := by
      obtain ⟨p,hp,hlen⟩ := hH.connected.exists_path_of_dist x y
      have hh := path_length ht (p.map iso.toHom) (hp.map (f := iso.toHom) iso.injective)
      change (p.map iso.toHom).length = G.dist (e x) (e y) at hh
      simpa [hlen] using hh
    have rootEq : H.dist u = fun t => G.dist none (e t) := funext (fun t => by rw [ds,eu])
    have readEq : (fun q : Query V => H.dist q.1 q.2) =
        (fun q => G.dist (e q.1) (e q.2)) := funext (fun _ => ds _ _)
    have hsol := correct H hH
    rw [rootEq,readEq] at hsol
    apply bad
    unfold after'
    rw [run_map]
    intro x y
    have hxy := hsol (e.symm x) (e.symm y)
    simpa only [ds,Equiv.apply_symm_apply] using hxy
  · intro hk
    induction hk with
    | refl => exact sweep_upper (by omega) u
    | step _ ih =>
      obtain ⟨s,hs⟩ := ih
      exact ⟨fun d => weaken (s d),fun G ht => (by simpa only [run_weaken] using hs G ht)⟩

private def batchThen {V O} {j : ℕ} : {k : ℕ} → (Fin k → Query V) →
    ((Fin k → ℕ) → Plan V O j) → Plan V O (j+k)
  | 0, _, out => out Fin.elim0
  | k+1, qs, out => .ask (qs 0) fun ans =>
      batchThen (fun i : Fin k => qs i.succ) (fun rest => out (Fin.cons ans rest))

private theorem run_batchThen {V O} (read : Query V → ℕ) (qs : Fin k → Query V)
    (out : (Fin k → ℕ) → Plan V O j) :
    (batchThen qs out).run read = (out (fun i => read (qs i))).run read := by
  induction k with
  | zero => exact congrArg (fun a => (out a).run read) (Subsingleton.elim _ _)
  | succ k ih =>
    simp only [batchThen,Plan.run,ih]
    apply congrArg (fun a => (out a).run read)
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Execute all root queries once before invoking the continuation. -/
noncomputable def initialSweep {V O : Type*} [Fintype V] (u : V)
    (after : (V → ℕ) → Plan V O k) : Plan V O (k + (Fintype.card V - 1)) := by
  classical
  let s := (univ : Finset V).erase u
  have hc : Fintype.card s = Fintype.card V - 1 := by rw [Fintype.card_coe]; simp [s]
  let e := Fintype.equivFinOfCardEq hc
  exact batchThen (fun i => (u,(e.symm i).val)) fun ans =>
    after (fun t => if h : t ∈ s then ans (e ⟨t,h⟩) else 0)

theorem initialSweep_run {V O : Type*} [Fintype V] (u : V) (G : SimpleGraph V)
    (after : (V → ℕ) → Plan V O k) :
    (initialSweep u after).run (fun q => G.dist q.1 q.2) =
      (after (G.dist u)).run (fun q => G.dist q.1 q.2) := by
  classical
  unfold initialSweep
  rw [run_batchThen]
  apply congrArg (fun d => (after d).run _)
  funext t
  by_cases ht : t = u <;> simp [ht]

/-- A budget for the complete algorithm includes the n-1 calls of its initial
sweep. An algorithm may stop early after the sweep. -/
theorem total_budget_exact {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V) (u : V) (total : ℕ) :
    (∃ (k : ℕ) (after : (V → ℕ) → Plan V (Query V) k),
      k + (Fintype.card V - 1) ≤ total ∧ ∀ G : SimpleGraph V, G.IsTree →
        IsDiametral G ((initialSweep u after).run (fun q => G.dist q.1 q.2))) ↔
      2 * Fintype.card V - 4 ≤ total := by
  simp only [initialSweep_run]
  constructor
  · rintro ⟨k,s,hk,hs⟩
    have := (complete_initial_sweep hn u k).mp ⟨s,hs⟩
    omega
  · intro ht
    obtain ⟨s,hs⟩ := sweep_upper (by omega) u
    exact ⟨_,s,by omega,hs⟩

/-- For the depth-two family alone, the exact post-sweep budget for the
numerical diameter is one less than the number of tips. -/
theorem numeric_family_exact (r k : ℕ) :
    (∃ s : Plan (Vertex (r+1)) ℕ k, ∀ z : Fin (r+1) → Bool,
      IsDiameter (graph z) (s.run (fun q => (graph z).dist q.1 q.2))) ↔ r ≤ k := by
  classical
  constructor
  · rintro ⟨s,hs⟩
    by_contra! h
    obtain ⟨z,hz⟩ := numeric_lower h s
    exact hz (hs z)
  · intro hk
    induction hk with
    | refl =>
      let qs (i : Fin r) : Query (Vertex (r+1)) := (some (.inr 0),some (.inr i.succ))
      refine ⟨batch qs (fun d => if ∃ i, d i = 4 then 4 else 3), ?_⟩
      intro z
      rw [batch_run]
      have he : (∃ i, (graph z).dist (qs i).1 (qs i).2 = 4) ↔ ∃ j, z j ≠ z 0 := by
        simp only [qs,graph_distance,D]
        constructor
        · rintro ⟨i,hi⟩
          exact ⟨i.succ, by grind⟩
        · rintro ⟨j,hj⟩
          revert hj
          refine Fin.cases (by simp) (fun i hi => ?_) j
          exact ⟨i,by simp [Ne.symm (Fin.succ_ne_zero i),Ne.symm hi]⟩
      simpa only [he] using numeric_value z
    | step _ ih =>
      obtain ⟨s,hs⟩ := ih
      exact ⟨weaken s,fun z => by simpa only [run_weaken] using hs z⟩

#print axioms sweep_upper
#print axioms complete_initial_sweep
#print axioms total_budget_exact
#print axioms numeric_family_exact
end KiwiLean.Wave59_7Sweep
