import KiwiLean.R412.ExecutableClock

/-! # Enumerating exact clock probes from explicit carrier representatives -/

set_option autoImplicit false

namespace KiwiLean.R412.Bump.Clock.ExactClock
open Adaptive

variable {X S : Type*} {M N m : ℕ}

def selectCell (T : Bump.Tower X M) (h : ℕ) (x : X) : Bump.Cell X M :=
  (T.padded h x, T.color h (T.padded h x) x)

def climbWith (T : Bump.Tower X M) (seed : ℕ → Bump.Cell X M → X)
    (j : ℕ) (t : Bump.Cell X M) : ℕ → Bump.Cell X M
  | 0 => t
  | k+1 => selectCell T (j-(k+1)) (seed (j-k) (climbWith T seed j t k))

def centresWith (T : Bump.Tower X M) (seed : ℕ → Bump.Cell X M → X)
    (j : ℕ) (t : Bump.Cell X M) (y : X) (h : ℕ) : X :=
  if h < j then seed (h+1) (climbWith T seed j t (j-(h+1))) else y

def probeWith (W : History X M) (seed : ℕ → Bump.Cell X M → X)
    (j : Fin (N+1)) (x y : X) : Probe X N :=
  ⟨j,x,centresWith W.tower seed j (selectCell W.tower j x) y⟩

def probesWith (W : History X M) (seed : ℕ → Bump.Cell X M → X)
    (vertices : List X) : List (Probe X N) :=
  (List.finRange (N+1)).flatMap fun j =>
    vertices.flatMap fun x => vertices.map fun y => probeWith W seed j x y

theorem length_probesWith (W : History X M) (seed : ℕ → Bump.Cell X M → X)
    (vertices : List X) :
    (probesWith (N := N) W seed vertices).length = (N+1)*(vertices.length*vertices.length) := by
  simp [probesWith,List.length_flatMap,List.sum_replicate]

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem climbWith_eq (T : Bump.Tower X M) (seed : ℕ → Bump.Cell X M → X)
    (he : ∀ h t, seed h t = T.seed h t) (j : ℕ) (t : Bump.Cell X M) (k : ℕ) :
    climbWith T seed j t k = T.climb j t k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [climbWith,Bump.Tower.climb,ih,he,selectCell,Bump.Tower.select]

omit [DecidableEq X] in
theorem probeWith_eq (W : History X M) (seed : ℕ → Bump.Cell X M → X)
    (he : ∀ h t, seed h t = W.tower.seed h t) (j : Fin (N+1)) (x y : X) :
    probeWith W seed j x y = probe W j x y := by
  simp only [probeWith,probe]
  congr 1
  funext h
  simp only [centresWith,Bump.Tower.centres,Bump.Tower.ancestor,
    climbWith_eq _ _ he,he,selectCell,Bump.Tower.select]

omit [DecidableEq X] in
theorem probesWith_cover (W : History X M) (seed : ℕ → Bump.Cell X M → X)
    (he : ∀ h t, seed h t = W.tower.seed h t)
    (vertices : List X) (hv : ∀ x, x ∈ vertices) {q : Probe X N}
    (hq : q ∈ probes W) : q ∈ probesWith W seed vertices := by
  obtain ⟨⟨j,x,y⟩,_,rfl⟩ := List.mem_map.mp hq
  unfold probesWith
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨x,hv x,List.mem_map.mpr ⟨y,hv y,probeWith_eq W seed he j x y⟩⟩⟩

variable {I Y ι : Type*} [PseudoMetricSpace Y] [Fintype ι] [DecidableEq ι] {b : ℕ}
    {P : System ι m} {d : Coordinates X m} {vertices : List X}
    {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

def runWithSeed (P : System ι m) (order : List ι) (b N : ℕ)
    (d : Coordinates X m) (vertices : List X)
    (plan : S → Point m → History X M)
    (seeds : S → Point m → ℕ → Bump.Cell X M → X)
    (next : S → Point m → Probe X N → S) (s : S) : Option (S × Point m) :=
  run P order b N d vertices (fun s z => probesWith (plan s z) (seeds s z) vertices) next s

theorem runWithSeed_spec {order : List ι} (ho : ∀ i, i ∈ order) (hbox : P.box)
    (hbits : P.bits b) (hbase : ∀ i, evaluate (P.row i) w ≤ P.rhs i)
    (hw : d.Witness w scales f N) (hm : 0 < m)
    (plan : S → Point m → History X M)
    (hg : ValidPlan I N P.feasible d vertices plan)
    (seeds : S → Point m → ℕ → Bump.Cell X M → X)
    (hseed : ∀ s z h t, seeds s z h t = (plan s z).tower.seed h t)
    (hv : ∀ x, x ∈ vertices)
    (next : S → Point m → Probe X N → S) (s : S) :
    let A := cutBound N (Fintype.card X)
    ∃ t z, ∃ C : Clock X I M N m,
      runWithSeed P order b N d vertices plan seeds next s = some (t,z) ∧
      P.feasible z ∧ Precision z (solutionBits m (Fintype.card ι) b A) ∧
      C.coor = d ∧ C.vertices = vertices ∧ C.values = z ∧ C.Input ∧ C.Complete (plan t z) ∧
      (∀ x y, pdist ((plan t z).previous 0) x y = 0) ∧ C.Passing (plan t z) :=
  run_spec ho hbox hbits hbase hw hm plan hg
    (fun s z => probesWith (plan s z) (seeds s z) vertices)
    (fun s z _ hq => probesWith_cover (plan s z) (seeds s z) (hseed s z) vertices hv hq)
    next s

#print axioms length_probesWith
#print axioms probesWith_cover
#print axioms runWithSeed_spec

end KiwiLean.R412.Bump.Clock.ExactClock
