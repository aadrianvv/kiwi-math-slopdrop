import KiwiLean.R412.UsedRunChart
import KiwiLean.R412.UsedShape

/-! The maximal live runs are now the edges of a single intrinsic
chart on the *same* metric space as the fine used union. Thus source
interpolation, coverage and the inverse inequality survive unchanged.
Both shared endpoint intersections and the traversals of fine gaps
are checked in the compressed coordinates. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive
namespace Diagram.Split

variable {V E Y W Z : Type*} [MetricSpace Z] {H : Diagram V E} {S : H.Split Y} {U : Finset S.Gap}
    {K : Diagram W U} {T : Host Z U} {p : W → Z}
    (a : W ↪ Y)
    (asrc : ∀ g, a (K.src g) = S.diagram.src g.val)
    (adst : ∀ g, a (K.dst g) = S.diagram.dst g.val)

include asrc adst in
theorem exists_end_preimage (x : {x // S.RunEnd U x}) : ∃ w, a w=x.val := by
  rcases x.property with ⟨r,h|h⟩
  · exact ⟨K.src r.first,(asrc _).trans h.symm⟩
  · exact ⟨K.dst r.last,(adst _).trans h.symm⟩

def endPreimage (x : {x // S.RunEnd U x}) : W := (exists_end_preimage a asrc adst x).choose

theorem endPreimage_spec (x : {x // S.RunEnd U x}) : a (endPreimage a asrc adst x)=x.val :=
  (exists_end_preimage a asrc adst x).choose_spec

theorem run_start (A : K.Intrinsic T p) (r : S.LiveRun U) :
    runChart a asrc adst A r 0=p (endPreimage a asrc adst ((S.runDiagram U).src r)) := by
  have H := (runMarch a asrc adst A r).start
  unfold runChart
  rw [Diagram.Glued.clamp_id ⟨le_rfl,(runLength_pos A r).le⟩,H]
  congr 1
  apply a.injective
  rw [asrc,endPreimage_spec]
  rfl

theorem run_finish (A : K.Intrinsic T p) (r : S.LiveRun U) :
    runChart a asrc adst A r (runLength T r)=
      p (endPreimage a asrc adst ((S.runDiagram U).dst r)) := by
  have H := (runMarch a asrc adst A r).finish
  unfold runChart
  rw [Diagram.Glued.clamp_id ⟨(runLength_pos A r).le,le_rfl⟩,H]
  congr 1
  apply a.injective
  rw [adst,endPreimage_spec]
  rfl

structure AtKnot (T : Host Z U) (r : S.LiveRun U) (s : ℝ) (y : Y) where
  idx : ℕ
  low : r.lo ≤ idx
  high : idx ≤ r.hi
  coin : (S.path r.edge)[idx]'(by rw [S.path_length];have := r.bound;omega)=y
  clock : s=March.runningCost T r.piece (idx-r.lo)

include asrc adst in
theorem knot_of_tip (r : S.LiveRun U) {i : ℕ} (hi : i<r.span) {s : ℝ} {w : W}
    (tip : K.Tip T.length (r.piece i) s w) :
    Nonempty (AtKnot T r (March.runningCost T r.piece i+s) (a w)) := by
  have hr : r.lo+i<r.hi := by dsimp [LiveRun.span] at hi;omega
  rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨⟨r.lo+i,by omega,by omega,?_,by rw [Nat.add_sub_cancel_left,add_zero]⟩⟩
    have q := (asrc (r.piece i)).symm
    change (S.path (r.piece i).val.1)[(r.piece i).val.2.val]'(by
      rw [S.path_length];have := (r.piece i).val.2.isLt;omega)=_ at q
    simpa only [r.piece_edge i,r.piece_idx hi] using q
  · refine ⟨⟨r.lo+(i+1),by omega,by omega,?_,?_⟩⟩
    · have q := (adst (r.piece i)).symm
      change (S.path (r.piece i).val.1)[(r.piece i).val.2.val+1]'(by
        rw [S.path_length];have := (r.piece i).val.2.isLt;omega)=_ at q
      simpa only [r.piece_edge i,r.piece_idx hi,Nat.add_assoc] using q
    · rw [Nat.add_sub_cancel_left,March.prefix_succ]

namespace AtKnot

theorem same_of_interior {r R : S.LiveRun U} {s t : ℝ} {y : Y}
    (B : AtKnot T r s y) (C : AtKnot T R t y)
    (lo : r.lo<B.idx) (hi : B.idx<r.hi) :
    r=R ∧ s=t := by
  have bound : B.idx≤(S.inner r.edge).length := by have := r.bound;omega
  have hB : B.idx<(S.path r.edge).length := by rw [S.path_length];omega
  have hC : C.idx<(S.path R.edge).length := by rw [S.path_length];have := C.high;have := R.bound;omega
  have hb₀ : S.slice r.edge (B.idx-1) B.idx ((S.path r.edge)[B.idx]'hB) :=
    (S.slice_path_iff bound hB).mpr ⟨rfl,by omega,le_rfl⟩
  have hh : S.slice r.edge (B.idx-1) B.idx y :=
    Eq.mp (congrArg (S.slice r.edge (B.idx-1) B.idx) B.coin) hb₀
  have hc₀ : S.slice r.edge (B.idx-1) B.idx ((S.path R.edge)[C.idx]'hC) :=
    Eq.mpr (congrArg (S.slice r.edge (B.idx-1) B.idx) C.coin) hh
  have he := (S.slice_path_iff bound hC).mp hc₀
  have idx : C.idx=B.idx := by have := he.2.1;have := he.2.2;omega
  have h : r=R := by
    rcases LiveRun.self_or_ordered he.1 with h|h|h
    · exact h
    · have := C.low;omega
    · have := C.high;omega
  subst R
  rw [B.clock,C.clock,idx]
  exact ⟨rfl,rfl⟩

theorem tip_of_end {r : S.LiveRun U} {s : ℝ} {y : Y} (B : AtKnot T r s y)
    (h : B.idx=r.lo ∨ B.idx=r.hi) :
    ∃ v : {x // S.RunEnd U x}, v.val=y ∧ (S.runDiagram U).Tip (runLength T) r s v := by
  rcases h with h|h
  · have eq : s=0 := by rw [B.clock,h,Nat.sub_self,March.prefix_zero]
    have hc : S.diagram.src r.firstGap=y := by simpa only [h,r.lo_at] using B.coin
    exact ⟨(S.runDiagram U).src r,hc,.inl ⟨eq,rfl⟩⟩
  · have eq : s=runLength T r := B.clock.trans
      (congrArg (fun i => March.runningCost T r.piece (i-r.lo)) h)
    have hc : S.diagram.dst r.lastGap=y := by simpa only [h,r.hi_at] using B.coin
    exact ⟨(S.runDiagram U).dst r,hc,.inr ⟨eq,rfl⟩⟩

theorem same_or_tip {r R : S.LiveRun U} {s t : ℝ} {y : Y}
    (B : AtKnot T r s y) (C : AtKnot T R t y) :
    (r=R ∧ s=t) ∨ ∃ v, (S.runDiagram U).Tip (runLength T) r s v ∧
      (S.runDiagram U).Tip (runLength T) R t v := by
  by_cases hb : r.lo<B.idx ∧ B.idx<r.hi
  · exact .inl (B.same_of_interior C hb.1 hb.2)
  by_cases hc : R.lo<C.idx ∧ C.idx<R.hi
  · exact .inl (by obtain ⟨h,h'⟩ := C.same_of_interior B hc.1 hc.2; exact ⟨h.symm,h'.symm⟩)
  obtain ⟨u,hu,ht⟩ := B.tip_of_end (by have := B.low;have := B.high;omega)
  obtain ⟨v,hv,ht'⟩ := C.tip_of_end (by have := C.low;have := C.high;omega)
  have eq : v=u := Subtype.ext (hv.trans hu.symm)
  exact .inr ⟨u,ht,eq ▸ ht'⟩

end AtKnot

theorem run_aligned (A : K.Intrinsic T p) :
    (S.runDiagram U).Aligned (runLength T) (runChart a asrc adst A) := by
  intro r s hs R t ht he
  obtain ⟨i,hi,x,hx,rfl⟩ := March.prefix_cover T r.piece (fun j => (A.positive (r.piece j)).le) r.span_pos hs
  obtain ⟨j,hj,y,hy,rfl⟩ := March.prefix_cover T R.piece (fun j => (A.positive (R.piece j)).le) R.span_pos ht
  rw [runChart_at a asrc adst A r hi hx,runChart_at a asrc adst A R hj hy] at he
  rcases A.aligned _ _ hx _ _ hy he with ⟨eq,u⟩|⟨z,g,h⟩
  · have runs : r=R := LiveRun.same_of_piece hi hj eq
    subst R
    have inds := r.piece_injective hi hj eq
    subst j
    exact .inl ⟨rfl,by rw [u]⟩
  obtain ⟨B⟩ := knot_of_tip a asrc adst r hi g
  obtain ⟨C⟩ := knot_of_tip a asrc adst R hj h
  exact B.same_or_tip C

theorem run_cover (A : K.Intrinsic T p) (z : Z) :
    ∃ r, ∃ t∈Set.Icc 0 (runLength T r), z=runChart a asrc adst A r t := by
  obtain ⟨e,s,hs,eq⟩ := T.cover z
  obtain ⟨r,i,hi,rfl⟩ := LiveRun.piece_from_used e
  exact ⟨r,_,piece_pos_mem A r hi hs,eq.trans (runChart_at a asrc adst A r hi hs).symm⟩

theorem run_simulate (A : K.Intrinsic T p) {x y : Z} {d : ℝ}
    (J : Journey T.length T.atPos x y d) :
    Journey (runLength T) (runChart a asrc adst A) x y d := by
  induction J with
  | stay => exact .stay _
  | step e s t hs ht =>
    obtain ⟨r,i,hi,rfl⟩ := LiveRun.piece_from_used e
    have q := Journey.step (w:=runLength T) (f:=runChart a asrc adst A) r _ _ (piece_pos_mem A r hi hs) (piece_pos_mem A r hi ht)
    simpa only [runChart_at a asrc adst A r hi hs,runChart_at a asrc adst A r hi ht,
      add_sub_add_left_eq_sub] using q
  | join _ _ ih ih' => exact .join ih ih'

theorem run_intrinsic [Fintype E] (A : K.Intrinsic T p) :
    ∃ (B : Host Z (S.LiveRun U)),
      (S.runDiagram U).Intrinsic B (fun v => p (endPreimage a asrc adst v)) ∧
      (S.runDiagram U).Whole ∧ B.length=runLength T ∧ B.atPos=runChart a asrc adst A := by
  have ha := run_aligned a asrc adst A
  have hc := run_cover a asrc adst A
  have hi (x y : Z) (r : ℝ) (hr : dist x y<r) :
      ∃ s<r, Journey (runLength T) (runChart a asrc adst A) x y s := by
    obtain ⟨s,hs,h⟩ := A.approx x y r hr
    exact ⟨s,hs,run_simulate a asrc adst A h⟩
  have he (r : S.LiveRun U) (s : ℝ) (hs : s∈Set.Icc 0 (runLength T r))
      (R : S.LiveRun U) (t : ℝ) (ht : t∈Set.Icc 0 (runLength T R)) :
      min (min s (runLength T r-s)) |s-t| ≤
        dist (runChart a asrc adst A r s) (runChart a asrc adst A R t) := by
    by_contra! h
    obtain ⟨d,hd,j⟩ := hi _ _ _ h
    exact hd.not_ge (ha.journey hc j (S:=univ)
      (fun e he => (he (mem_univ e)).elim) hs ht rfl rfl).exit
  let B : Host Z (S.LiveRun U) := ⟨runLength T,runChart a asrc adst A,runChart_lip a asrc adst A,hc,he⟩
  have BI : (S.runDiagram U).Intrinsic B (fun v => p (endPreimage a asrc adst v)) :=
    ⟨⟨fun r => (runLength_pos A r).le,run_start a asrc adst A,run_finish a asrc adst A⟩,
      runLength_pos A,ha,hi⟩
  refine ⟨B,BI,?_,rfl,rfl⟩
  have tips (x : {x // S.RunEnd U x}) :
      ∃ r s, s∈Set.Icc 0 (B.length r) ∧ (S.runDiagram U).Tip B.length r s x ∧
        p (endPreimage a asrc adst x)=B.atPos r s := by
    rcases x.property with ⟨r,h|h⟩
    · have hx : x=(S.runDiagram U).src r := Subtype.ext h
      rw [hx]
      exact ⟨r,0,⟨le_rfl,(BI.positive r).le⟩,.inl ⟨rfl,rfl⟩,(BI.start r).symm⟩
    · have hx : x=(S.runDiagram U).dst r := Subtype.ext h
      rw [hx]
      exact ⟨r,B.length r,⟨(BI.positive r).le,le_rfl⟩,.inr ⟨rfl,rfl⟩,(BI.finish r).symm⟩
  intro u v
  obtain ⟨r,s,hs,h₁,h₁'⟩ := tips u
  obtain ⟨R,t,ht,h₂,h₂'⟩ := tips v
  obtain ⟨d,_,J⟩ := BI.approx (p (endPreimage a asrc adst u)) (p (endPreimage a asrc adst v))
    _ (lt_add_one _)
  have l := BI.aligned.paid_journey (fun e => (BI.positive e).le) B.cover J hs ht h₁' h₂'
  obtain ⟨Q,hQ,_⟩ := l.of_tips h₁ h₂ (fun e => (BI.positive e).le)
  exact hQ.mono (subset_univ _)

#print axioms run_aligned
#print axioms run_intrinsic

end Diagram.Split
end KiwiLean.R412.Routing

