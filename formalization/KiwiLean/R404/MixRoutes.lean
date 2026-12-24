import KiwiLean.R404.MixCrown
import KiwiLean.R404.FiveMesh

/-! # Four disjoint signed routes across the annular gap -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five

variable {R Q m l h N : ℕ} {u v : Fin 4 → Site}

structure Span (R Q m l h N : ℕ) (u v : Fin 4 → Site) where
  nodes : Fin 4 → Finset Site
  dest : Fin 4 → Site
  length : ∀ i, (nodes i).card ≤ N
  way : ∀ i, route (nodes i) h (u i) (dest i)
  last : ∀ i, dest i ∈ nodes i
  close : ∀ i, latticeDist (v i) (dest i) ≤ h
  apart : Pairwise fun i j => Disjoint (tube (nodes i) h) (tube (nodes j) h)
  range : ∀ i, ∀ x ∈ tube (nodes i) h, R < 2*latticeDist 0 x ∧ latticeDist 0 x < 2*Q
  left : ∀ i, ∀ x ∈ tube (nodes i) h, latticeDist 0 x ≤ R → latticeDist (u i) x + h ≤ 2*m
  right : ∀ i, ∀ x ∈ tube (nodes i) h, Q ≤ latticeDist 0 x → latticeDist (v i) x + h ≤ 2*l

theorem span (A : Patches R m h u) (B : Patches Q l h v) (rp : 2 ≤ R) (rq : 4*R ≤ Q)
    (mr : m ≤ R) (ml : m ≤ l) (sep : 1200*h < m) (many : Q ≤ R + N*(h/64)) :
    Nonempty (Span R Q m l h (N+1) u v) := by
  let f : Fin 5 → Fin 4 := ![0,1,2,3,0]
  have rev (i : Fin 4) : f i.castSucc = i := by fin_cases i <;> rfl
  have pq : R < Q := by omega
  let arc (i : Fin 4) := ray R Q (A.key i) (B.key i)
  let step (j : ℕ) := min (R+j*(h/64)) Q
  have st : step 0 = R := by simp only [step,zero_mul,add_zero,min_eq_left pq.le]
  have en : step N = Q := min_eq_right many
  have slow (j : ℕ) : step j ≤ step (j+1) + h/64 ∧ step (j+1) ≤ step j + h/64 := by
    unfold step;rw [Nat.succ_mul];omega
  let S : Sample 0 R Q h N (fun i => u (f i)) :=
    ⟨fun i => arc (f i),
      fun i _ lo hi => cyclic_dist (angular_bound pq (A.bounds (f i)) (B.bounds (f i)) lo hi),
      fun i _ _ _ a _ => ray_speed pq a
        (by have := A.bounds (f i);have := B.bounds (f i);omega)
        (by have := A.bounds (f i);have := B.bounds (f i);omega),
      step,by
        intro i;unfold arc;rw [st,ray_start pq];exact A.near (f i),
      fun _ => le_min (Nat.le_add_right ..) pq.le,fun _ => min_le_right _ _,slow⟩
  let dest i := S.arc (Fin.castSucc i) (S.step N)
  have last (i) : latticeDist (v i) (dest i) ≤ h := by
    change latticeDist (v i) (arc (f i.castSucc) (step N)) ≤ h
    unfold arc;rw [rev,en,ray_finish pq];exact B.near _
  have gap (i j : Fin 4) (lt : i < j) (r) (low : R ≤ r) (high : r ≤ Q) :
      m ≤ latticeDist (arc i r) (arc j r) :=
    ray_gap pq (A.bounds i) (B.bounds i) (A.bounds j) (B.bounds j) low high (A.gap i j lt)
      (by have := B.gap i j lt;omega)
  refine ⟨⟨fun i => S.mesh i.castSucc,dest,fun i => S.length _,?_,
    fun i => S.member i.castSucc N le_rfl,last,?_,?_,?_,?_⟩⟩
  · intro i
    have H := S.way i.castSucc
    rw [rev] at H
    exact H
  · intro i j ne
    apply S.avoid sep (B:=R) le_rfl pq.le _ (fun _ _ lo hi => (hi.not_ge lo).elim)
    intro r lo hi
    change m ≤ latticeDist (arc (f i.castSucc) r) (arc (f j.castSucc) r)
    rw [rev,rev]
    rcases lt_or_gt_of_ne ne with a|a
    · exact gap _ _ a _ lo hi
    rw [latticeDist_comm];exact gap _ _ a _ lo hi
  · intro i x hx
    obtain ⟨r,rr,hr,_,lr,ur⟩ := S.coords (i:=i.castSucc) hx
    omega
  · intro i x hx low
    have H := S.localized (i:=i.castSucc) (by omega : 600*h ≤ m) hx (Or.inl ⟨st,low⟩)
    simpa only [rev] using H
  intro i x hx high
  obtain ⟨r,rr,hr,dx,lr,ur⟩ := S.coords (i:=i.castSucc) hx
  have d := latticeDist_triangle (v i) (dest i) x
  have e := latticeDist_triangle (dest i) (S.arc i.castSucc r) x
  have g : latticeDist (dest i) (S.arc i.castSucc r) ≤ 64*(Q-r)+64*(r-Q) := by
    have a := S.lipschitz i.castSucc (S.low N) (S.high N) rr hr
    change latticeDist (dest i) _ ≤ 64*(step N-r)+64*(r-step N) at a
    rwa [en] at a
  have := last i
  omega

#print axioms span
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
