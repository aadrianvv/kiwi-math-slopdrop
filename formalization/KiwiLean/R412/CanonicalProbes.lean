import KiwiLean.R412.CanonicalHistory
import KiwiLean.R412.ExecutableClockProbes
import KiwiLean.R412.LPClockCost

/-!
# R412: the adaptive solver using self-represented carrier labels

The executable input is just the carrier maps and padding index at
each query. It does not contain representative maps, real metrics,
a proof of completeness or an enumeration of a quotient. The proof
that the tower is suitable may refer to a history with real metrics;
that history is not used by the executable kernel.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Clock

open Adaptive

variable {X I S : Type*} [Fintype X] [DecidableEq X] {m M N k : ℕ}
    {P : Point m → Prop} {d : Coordinates X m} {vertices : List X}

def NamedPlan (I : Type*) (N : ℕ) (P : Point m → Prop) (d : Coordinates X m)
    (vertices : List X) (T : S → Point m → Tower X M) : Prop :=
  ∃ plan : S → Point m → History X M, ValidPlan I N P d vertices plan ∧
    ∀ s z, (plan s z).tower = T s z ∧ (T s z).SelfNamed

theorem Supplies.named_plan (H : Supplies I (4096*k) N P d vertices)
    (x : X) (hv : ∀ x, x ∈ vertices) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ T : S → Point m → Tower X (4096*k), NamedPlan I N P d vertices T := by
  have he (z : Point m) : ∃ W : History X (4096*k), W.tower.SelfNamed ∧
      (P z → ∃ C : Clock X I (4096*k) N m,
        C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete W ∧
          ∀ x y, pdist (W.previous 0) x y = 0) := by
    by_cases hz : P z
    · obtain ⟨C,hd,hv',hz',hc⟩ := H z hz
      obtain ⟨W,hw,hi,hname⟩ := hc.build_named x (initial X) hv hk hn
      exact ⟨W,hname,fun _ => ⟨C,hd,hv',hz',hc,hw,fun _ _ => by rw [hi]; rfl⟩⟩
    let T : Tower X (4096*k) := ⟨x,fun _ _ _ => x,fun _ _ => ⟨0,by omega⟩⟩
    exact ⟨⟨T,fun _ => ⟨fun _ _ => x,fun _ _ _ => x⟩,fun _ => initial X⟩,
      fun _ _ _ => rfl,fun h => (hz h).elim⟩
  choose w hw using he
  exact ⟨fun _ z => (w z).tower,fun _ => w,fun _ z => (hw z).2,
    fun _ z => ⟨rfl,(hw z).1⟩⟩

namespace ExactClock

def namedProbes (T : Tower X M) (vertices : List X) : List (Probe X N) :=
  (List.finRange (N+1)).flatMap fun j =>
    vertices.flatMap fun x => vertices.map fun y =>
      ⟨j,x,centresWith T T.fastSeed j (selectCell T j x) y⟩

omit [Fintype X] in
lemma namedProbes_length (T : Tower X M) (vertices : List X) :
    (namedProbes (N := N) T vertices).length = (N+1)*(vertices.length*vertices.length) := by
  simp [namedProbes,List.length_flatMap,List.sum_replicate]

lemma namedProbes_cover {W : History X M} (H : W.tower.SelfNamed)
    (hv : ∀ x, x ∈ vertices) {q : Probe X N} (hq : q ∈ probes W) :
    q ∈ namedProbes W.tower vertices :=
  probesWith_cover W W.tower.fastSeed (Tower.fastSeed_eq H) vertices hv hq

variable {Y ι : Type*} [PseudoMetricSpace Y] [Fintype ι] [DecidableEq ι] {b : ℕ}
    {Q : System ι m} {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

def solve (P : System ι m) (order : List ι) (b N : ℕ)
    (d : Coordinates X m) (vertices : List X)
    (T : S → Point m → Tower X M)
    (next : S → Point m → Probe X N → S) (s : S) :=
  counted P order b N d vertices (fun s z => namedProbes (T s z) vertices) next s

theorem solve_spec {order : List ι} (ho : ∀ i, i ∈ order) (hbox : Q.box)
    (hbits : Q.bits b) (hbase : ∀ i, evaluate (Q.row i) w ≤ Q.rhs i)
    (hw : d.Witness w scales f N) (hm : 0 < m)
    (T : S → Point m → Tower X M) (hg : NamedPlan I N Q.feasible d vertices T)
    (hv : ∀ x, x ∈ vertices) (next : S → Point m → Probe X N → S) (s : S) :
    let A := cutBound N (Fintype.card X)
    let r := solve Q order b N d vertices T next s
    r.2 ≤ lpInspections m (Fintype.card ι) order.length b A ∧
    ∃ t z, ∃ C : Clock X I M N m, ∃ W : History X M,
      r.1 = some (t,z) ∧ Q.feasible z ∧ Precision z (solutionBits m (Fintype.card ι) b A) ∧
      C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete W ∧
      W.tower = T t z ∧ (∀ x y, pdist (W.previous 0) x y = 0) ∧ C.Passing W := by
  intro A r
  let lists := fun s z => namedProbes (N := N) (T s z) vertices
  obtain ⟨h,_,hc⟩ := counted_spec ho hbox hbits hm hv d lists next s
  obtain ⟨plan,hg,he⟩ := hg
  have hcov (s : S) (z : Point m) (q : Probe X N) (hq : q ∈ probes (plan s z)) :
      q ∈ lists s z := by
    obtain ⟨ha,hb⟩ := he s z
    unfold lists
    rw [← ha] at hb ⊢
    exact namedProbes_cover hb hv hq
  obtain ⟨t,z,C,hr,hz,hp,hd,hv',hz',hi,hc',h0,ht⟩ :=
    run_spec ho hbox hbits hbase hw hm plan hg lists hcov next s
  exact ⟨hc,t,z,C,plan t z,(h ⟨z,hz⟩).trans hr,hz,hp,hd,hv',hz',hi,hc',(he t z).1,h0,ht⟩

#print axioms Supplies.named_plan
#print axioms namedProbes_length
#print axioms solve_spec
end ExactClock
end KiwiLean.R412.Bump.Clock
