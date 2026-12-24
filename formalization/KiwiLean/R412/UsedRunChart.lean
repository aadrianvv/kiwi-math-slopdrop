import KiwiLean.R412.UsedMaximalRuns
import KiwiLean.R412.UsedChainMarch

/-! The local parameter charts of the compressed used graph.
Each maximal run has one translated subarc for every fine edge
in its consecutive order. The piecewise-linear concatenation
preserves the input metric on the underlying point space. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive
namespace Diagram.Split

variable {V E Y W Z : Type*} [MetricSpace Z] {H : Diagram V E} {S : H.Split Y} {U : Finset S.Gap}

namespace LiveRun

def span (r : S.LiveRun U) := r.hi-r.lo

theorem span_pos (r : S.LiveRun U) : 0<r.span := Nat.sub_pos_of_lt r.ordered

def first (r : S.LiveRun U) : U := ⟨r.firstGap,r.first_mem⟩
def last (r : S.LiveRun U) : U := ⟨r.lastGap,r.last_mem⟩

def piece (r : S.LiveRun U) (i : ℕ) : U :=
  if h : i<r.span then
    let l : r.lo+i≤(S.inner r.edge).length := by dsimp [span] at h;have := r.bound;omega
    ⟨S.gapAt r.edge (r.lo+i) l,r.live (r.lo+i) l (by omega) (by dsimp [span] at h;omega)⟩
  else r.first

theorem piece_edge (r : S.LiveRun U) (i : ℕ) : (r.piece i).val.1=r.edge := by
  unfold piece
  split <;> rfl

theorem piece_idx (r : S.LiveRun U) {i : ℕ} (h : i<r.span) :
    (r.piece i).val.2.val=r.lo+i := by
  unfold piece
  rw [dite_eq_left h]

theorem piece_first (r : S.LiveRun U) : r.piece 0=r.first := by
  simp only [piece,dite_eq_left r.span_pos,first,firstGap,Nat.add_zero]

theorem piece_last (r : S.LiveRun U) : r.piece (r.span-1)=r.last := by
  apply Subtype.ext
  unfold piece last lastGap
  have hp : r.span-1<r.span := by have := r.span_pos;omega
  rw [dite_eq_left hp]
  exact congrArg (fun j : Fin ((S.inner r.edge).length+1) => (⟨r.edge,j⟩ : S.Gap))
    (Fin.ext (by dsimp [span]; have := r.ordered; omega))

theorem piece_injective (r : S.LiveRun U) {i j : ℕ} (hi : i<r.span) (hj : j<r.span)
    (eq : r.piece i=r.piece j) : i=j := by
  have H := congrArg (fun e : U => e.val.2.val) eq
  rw [r.piece_idx hi,r.piece_idx hj] at H
  omega

theorem piece_neighbor (r : S.LiveRun U) {i : ℕ} (hi : i+1<r.span) :
    S.diagram.dst (r.piece i).val=S.diagram.src (r.piece (i+1)).val := by
  have hs : i<r.span := by omega
  unfold piece
  rw [dite_eq_left hs,dite_eq_left hi]
  rfl

theorem piece_from_used (e : U) : ∃ (r : S.LiveRun U) (i : ℕ), i<r.span ∧ r.piece i=e := by
  let r := S.runOf e
  obtain ⟨es,aa,bb⟩ := S.runOf_spec e
  let i := e.val.2.val-r.lo
  have hi : i<r.span := by dsimp [i,span,r];omega
  refine ⟨r,i,hi,Subtype.ext ?_⟩
  apply Sigma.ext
  · exact (r.piece_edge i).trans es
  · have eq := r.piece_idx hi
    have pos : (r.piece i).val.2.val=e.val.2.val := by rw [eq];dsimp [i,r];omega
    have ge := (r.piece_edge i).trans es
    exact (Fin.heq_ext_iff (congrArg (fun e => (S.inner e).length+1) ge)).mpr pos

theorem same_of_piece {r R : S.LiveRun U} {i j : ℕ} (hi : i<r.span) (hj : j<R.span)
    (eq : r.piece i=R.piece j) : r=R := by
  have es := congrArg (fun e : U => e.val.1) eq
  rw [r.piece_edge i,R.piece_edge j] at es
  have ix := congrArg (fun e : U => e.val.2.val) eq
  rw [r.piece_idx hi,R.piece_idx hj] at ix
  exact LiveRun.eq_of_overlap es (k:=r.lo+i) (by omega)
    (by dsimp [span] at hi;omega) (by omega) (by dsimp [span] at hj;omega)

end LiveRun

variable {K : Diagram W U} {T : Host Z U} {p : W → Z}
  (a : W ↪ Y)
  (asrc : ∀ g, a (K.src g) = S.diagram.src g.val)
  (adst : ∀ g, a (K.dst g) = S.diagram.dst g.val)

include asrc adst in
theorem run_chain (A : K.Intrinsic T p) (r : S.LiveRun U) :
    ∃ J : March T (p (K.src r.first)) (p (K.dst r.last)) (March.runningCost T r.piece r.span),
      ∀ i<r.span, ∀ s∈Set.Icc 0 (T.length (r.piece i)),
        J.run (March.runningCost T r.piece i+s)=T.atPos (r.piece i) s := by
  let v (i : ℕ) := if i<r.span then p (K.src (r.piece i)) else p (K.dst r.last)
  have st (i : ℕ) (hi : i<r.span) : T.atPos (r.piece i) 0=v i := by
    simpa only [v,ite_eq_left hi] using A.start (r.piece i)
  have fn (i : ℕ) (hi : i<r.span) : T.atPos (r.piece i) (T.length (r.piece i))=v (i+1) := by
    rw [A.finish]
    by_cases h : i+1<r.span
    · simp only [v,ite_eq_left h]
      congr 1
      exact a.injective ((adst _).trans ((r.piece_neighbor h).trans (asrc _).symm))
    · have eq : i=r.span-1 := by omega
      have hv : v (i+1)=p (K.dst r.last) := by simp only [v,ite_eq_right h]
      rw [hv,eq,r.piece_last]
  obtain ⟨J,_,hJ⟩ := March.chain T r.piece v (fun g => (A.positive (r.piece g)).le) st fn
    (fun _ hi _ hj h => r.piece_injective hi hj h)
  have h₀ : v 0=p (K.src r.first) := by simp only [v,ite_eq_left r.span_pos,r.piece_first]
  have h₁ : v r.span=p (K.dst r.last) := by simp [v]
  rw [← h₀,← h₁]
  exact ⟨J,hJ⟩

def runLength (T : Host Z U) (r : S.LiveRun U) := March.runningCost T r.piece r.span

theorem runLength_pos (A : K.Intrinsic T p) (r : S.LiveRun U) : 0<runLength T r := by
  simpa only [runLength,March.prefix_zero] using
    March.prefix_strictMono T r.piece (fun i => A.positive (r.piece i)) r.span_pos

def runMarch (A : K.Intrinsic T p) (r : S.LiveRun U) :
    March T (p (K.src r.first)) (p (K.dst r.last)) (runLength T r) :=
  (run_chain a asrc adst A r).choose

theorem runMarch_at (A : K.Intrinsic T p) (r : S.LiveRun U) {i : ℕ} (hi : i<r.span)
    {s : ℝ} (hs : s∈Set.Icc 0 (T.length (r.piece i))) :
    (runMarch a asrc adst A r).run (March.runningCost T r.piece i+s)=T.atPos (r.piece i) s :=
  (run_chain a asrc adst A r).choose_spec i hi s hs

def runChart (A : K.Intrinsic T p) (r : S.LiveRun U) (t : ℝ) : Z :=
  (runMarch a asrc adst A r).run (Diagram.Glued.clamp (runLength T r) t)

theorem runChart_lip (A : K.Intrinsic T p) (r : S.LiveRun U) :
    LipschitzWith 1 (runChart a asrc adst A r) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  let J := runMarch a asrc adst A r
  exact (J.lip _ (Diagram.Glued.clamp_mem J.nn s) _
    (Diagram.Glued.clamp_mem J.nn t)).trans (Diagram.Glued.clamp_lip _ _ _)

theorem piece_pos_mem (A : K.Intrinsic T p) (r : S.LiveRun U) {i : ℕ}
    (hi : i<r.span) {s : ℝ} (hs : s∈Set.Icc 0 (T.length (r.piece i))) :
    March.runningCost T r.piece i+s∈Set.Icc 0 (runLength T r) :=
  ⟨add_nonneg (March.prefix_nonneg T r.piece (fun i => (A.positive (r.piece i)).le) i) hs.1,
    (add_le_add_right hs.2 _).trans ((March.prefix_succ T r.piece i).symm.le.trans
      (March.prefix_mono T r.piece (fun i => (A.positive (r.piece i)).le) (Nat.succ_le_of_lt hi)))⟩

theorem runChart_at (A : K.Intrinsic T p) (r : S.LiveRun U) {i : ℕ} (hi : i<r.span)
    {s : ℝ} (hs : s∈Set.Icc 0 (T.length (r.piece i))) :
    runChart a asrc adst A r (March.runningCost T r.piece i+s)=T.atPos (r.piece i) s := by
  unfold runChart
  rw [Diagram.Glued.clamp_id (piece_pos_mem A r hi hs)]
  exact runMarch_at a asrc adst A r hi hs

#print axioms LiveRun.piece_from_used
#print axioms run_chain
#print axioms runChart_at

end Diagram.Split
end KiwiLean.R412.Routing

