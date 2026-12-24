
import KiwiLean.R412.UsedSubdiagram
import KiwiLean.R412.ForestMarch

/-! The exact route union with its own intrinsic length metric. The
restriction is not the subspace metric: unused shortcuts are removed.
The map to the original host is 1-Lipschitz and carries the prescribed
source images, so the inverse bound is unchanged. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y : Type*} [MetricSpace Y]

namespace March

variable {T : Host Y E} {x y z : Y} {a b d : ℝ}

theorem back_onto (e : E) (hw : 0≤T.length e) :
    (back (T:=T) e hw).Onto e := by
  intro t ht
  refine ⟨T.length e-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
  change T.atPos e (T.length e-(T.length e-t))=T.atPos e t
  rw [sub_sub_cancel]

theorem join_onto_right (P : March T x y a) (Q : March T y z b)
    (h : Disjoint P.pieces Q.pieces) {e : E} (hq : Q.Onto e) :
    (P.join Q h).Onto e := by
  intro t ht
  obtain ⟨s,hs,he⟩ := hq t ht
  refine ⟨a+s,⟨add_nonneg P.nn hs.1,add_le_add_right hs.2 _⟩,?_⟩
  change P.switchAt Q (a+s)=T.atPos e t
  rwa [P.switch_right Q (le_add_of_nonneg_right hs.1),add_sub_cancel_left]

def unitRun (P : March T x y d) (t : ℝ) : Y :=
  P.run (d*Diagram.Glued.clamp 1 t)

theorem unitRun_lip (P : March T x y d) (hd : d≤1) :
    LipschitzWith 1 P.unitRun := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  have C (u : ℝ) : d*Diagram.Glued.clamp 1 u∈Set.Icc 0 d := by
    have H := Diagram.Glued.clamp_mem (by norm_num : (0:ℝ)≤1) u
    exact ⟨mul_nonneg P.nn H.1,mul_le_of_le_one_right P.nn H.2⟩
  refine (P.lip _ (C s) _ (C t)).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg P.nn]
  exact (mul_le_mul_of_nonneg_left (Diagram.Glued.clamp_lip 1 s t) P.nn).trans
    (mul_le_of_le_one_left (abs_nonneg _) hd)

theorem unitRun_start (P : March T x y d) : P.unitRun 0=x := by
  unfold unitRun
  rw [Diagram.Glued.clamp_id (by norm_num : (0:ℝ)∈Set.Icc 0 1),mul_zero,P.start]

theorem unitRun_finish (P : March T x y d) : P.unitRun 1=y := by
  unfold unitRun
  rw [Diagram.Glued.clamp_id (by norm_num : (1:ℝ)∈Set.Icc 0 1),mul_one,P.finish]

theorem unitRun_onto (P : March T x y d) {e : E} (h : P.Onto e)
    {t : ℝ} (ht : t∈Set.Icc 0 (T.length e)) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, P.unitRun s=T.atPos e t := by
  obtain ⟨u,hu,he⟩ := h t ht
  by_cases Hd : d=0
  · have E : u=0 := by linarith only [hu.1,hu.2,Hd]
    exact ⟨0,Set.left_mem_Icc.mpr zero_le_one,by
      rw [P.unitRun_start,← P.start,← E,he]⟩
  · have dp : 0<d := P.nn.lt_of_ne (Ne.symm Hd)
    have H : u/d∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 dp.le,(div_le_one dp).mpr hu.2⟩
    refine ⟨u/d,H,?_⟩
    unfold unitRun
    rw [Diagram.Glued.clamp_id H,show d*(u/d)=u by field_simp,he]

end March

theorem Diagram.Visits.march_full {H : Diagram V E} {x y : V} {A : Finset E} (h : H.Visits A x y)
    (T : Host Y E) (p : V → Y)
    (hs : ∀ e∈A, 0≤T.length e ∧ T.atPos e 0=p (H.src e) ∧
      T.atPos e (T.length e)=p (H.dst e)) :
    ∃ J : March T (p x) (p y) (∑ e∈A,T.length e), J.RunsOn A ∧ ∀ e∈A, J.Onto e := by
  induction h with
  | stay x =>
    rw [sum_empty]
    exact ⟨March.stay T (p x), by simp [March.RunsOn,March.stay], by simp⟩
  | forward e =>
    obtain ⟨he,h₁,h₂⟩ := hs e (mem_singleton_self _)
    rw [sum_singleton,← h₁,← h₂]
    exact ⟨March.direct e he, by simp [March.RunsOn,March.direct], by intro f hf; rw [mem_singleton.mp hf]; exact March.direct_onto e he⟩
  | backward e =>
    obtain ⟨he,h₁,h₂⟩ := hs e (mem_singleton_self _)
    rw [sum_singleton,← h₁,← h₂]
    exact ⟨March.back e he, by simp [March.RunsOn,March.back], by intro f hf; rw [mem_singleton.mp hf]; exact March.back_onto e he⟩
  | join _ _ hd ih ih' =>
    obtain ⟨P,hPS,hP⟩ := ih (fun e he => hs e (mem_union_left _ he))
    obtain ⟨Q,hQT,hQ⟩ := ih' (fun e he => hs e (mem_union_right _ he))
    have off : Disjoint P.pieces Q.pieces := disjoint_left.mpr
      (fun i hi hj => disjoint_left.mp hd (hPS i hi) (hQT i hj))
    rw [sum_union hd]
    refine ⟨P.join Q off, ?_, fun e he => ?_⟩
    · intro i hi
      change i ∈ P.pieces ∪ Q.pieces at hi
      exact (mem_union.mp hi).elim
        (fun h => mem_union_left _ (hPS i h)) (fun h => mem_union_right _ (hQT i h))
    rcases mem_union.mp he with he|he
    · exact P.join_onto Q off (hP e he)
    · exact P.join_onto_right Q off (hQ e he)

namespace Diagram.SourceRoutes

variable {H : Diagram V E} {G : SimpleGraph X} [Fintype X] [Nontrivial X]
    {O : Host Y E} {p : V → Y} {send : X → V}
    (R : H.SourceRoutes (G:=G) O.length send)

abbrev Space (base : X) := Diagram.IntervalPoints (R.Carrier base) (fun e : R.edges => O.length e.val)

theorem used_interpolation (A : H.Intrinsic O p) (hG : G.Connected)
    (hinj : Function.Injective send) (base : X) {D : ℝ} (D0 : 0≤D)
    (inv : ∀ x y, gd G x y≤D*dist (p (send x)) (p (send y))) :
    ∃ M : MetricSpace (R.Space base),
      let _ := M
      ∃ (T : Host (R.Space base) R.edges) (F : Interpolation G (R.Space base)),
        (R.usedDiagram hG base).Intrinsic T Sum.inl ∧
        (∀ x, F.send x=Sum.inl (R.useSend hG base x)) ∧
        ∀ x y, gd G x y≤D*dist (F.send x) (F.send y) := by
  let : Nonempty R.edges := R.edges_nonempty hG hinj
  let H₁ := R.usedDiagram hG base
  let w (e : R.edges) := O.length e.val
  let C := H₁.glued w (R.whole hG base) (fun e => A.positive e.val)
  let M := C.metric
  let _ := M
  let T := C.chart
  have intr : H₁.Intrinsic T Sum.inl := C.intrinsic
  have length_eq (e : R.edges) : T.length e=w e := rfl
  let f : R.Space base → Y := fun
    | .inl v => p v.val
    | .inr ⟨e,s⟩ => O.atPos e.val s.val
  have fchart (e : R.edges) {s : ℝ} (hs : s∈Set.Icc 0 (T.length e)) :
      f (T.atPos e s)=O.atPos e.val s := by
    rw [C.chart_pos hs]
    rcases H₁.loc_split w e hs with ⟨h,hEq⟩|⟨u,ht,hEq⟩
    · rw [hEq]
    · rw [hEq]
      have htip : H.Tip O.length e.val s u.val := by
        rcases ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · exact .inl ⟨h₁,congrArg Subtype.val h₂⟩
        · exact .inr ⟨h₁,congrArg Subtype.val h₂⟩
      exact (A.at_tip htip).symm
  have fLip : LipschitzWith 1 f := intr.lip f (fun e s hs t ht => by
    rw [fchart e hs,fchart e ht]
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
      lipschitzWith_iff_dist_le_mul.mp (O.lip e.val) s t)
  let s (x : X) : R.Space base := .inl (R.useSend hG base x)
  let d (x y : X) : ℝ := ∑ e∈R.subSupport (R.support x y), T.length e
  have d1 (x y : X) : d x y≤1 := (R.subSupport_sum (R.support_edges x y)).trans_le (R.budget x y)
  have marches (x y : X) (hxy : G.Adj x y) :
      ∃ J : March T (s x) (s y) (d x y), ∀ e∈R.subSupport (R.support x y), J.Onto e := by
    have P := R.visits_restrict hG base (R.route x y hxy) (R.source_linked hG base x)
      (R.source_linked hG base y) (R.support_edges x y)
    obtain ⟨J,_,hJ⟩ := P.march_full T Sum.inl (fun e _ => ⟨(intr.positive e).le,intr.start e,intr.finish e⟩)
    exact ⟨J,hJ⟩
  choose J Jcovers using marches
  let curve (x y : X) (u : ℝ) : R.Space base :=
    if h : G.Adj x y then (J x y h).unitRun u else s x
  let F : Interpolation G (R.Space base) := by
    refine ⟨s,curve,?_,?_,?_,?_⟩
    · intro x y
      by_cases h : G.Adj x y
      · simpa only [curve,dite_eq_left h] using (J x y h).unitRun_lip (d1 x y)
      · simp only [curve,dite_eq_right h]
        apply lipschitzWith_iff_dist_le_mul.mpr
        intro u v
        simp
    · intro x y
      by_cases h : G.Adj x y
      · simpa only [curve,dite_eq_left h] using (J x y h).unitRun_start
      · simp only [curve,dite_eq_right h]
    · intro x y hxy
      simpa only [curve,dite_eq_left hxy] using (J x y hxy).unitRun_finish
    · intro v
      obtain ⟨e,u,hu,rfl⟩ := T.cover v
      obtain ⟨⟨x,y⟩,_,he⟩ := mem_biUnion.mp e.property
      have adj : G.Adj x y := by
        by_contra n
        rw [R.quiet _ _ n] at he
        exact notMem_empty _ he
      obtain ⟨t,ht,eq⟩ := (J x y adj).unitRun_onto (Jcovers _ _ adj e (R.mem_subSupport.mpr he)) hu
      refine ⟨x,y,t,ht,?_⟩
      change T.atPos e u=curve x y t
      simpa only [curve,dite_eq_left adj] using eq.symm
  refine ⟨M,T,F,intr,fun _ => rfl,?_⟩
  intro x y
  have hg := lipschitzWith_iff_dist_le_mul.mp fLip (F.send x) (F.send y)
  rw [NNReal.coe_one,one_mul] at hg
  exact (inv x y).trans (mul_le_mul_of_nonneg_left hg D0)

#print axioms Diagram.Visits.march_full
#print axioms used_interpolation

end Diagram.SourceRoutes
end KiwiLean.R412.Routing

