import KiwiLean.R404.FiveMesh

/-! Finite routing from the angular interpolation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Relation Nolin.Gates
open scoped Classical

structure Rays (Q l h N : ℕ) (u : Fin 5 → Site) extends Trials h N where
  dest : Fin 5 → Site
  way : ∀ i, route (nodes i) h (u i) (dest i)
  finish : ∀ i, ∀ z ∈ boxAround (dest i) h, 10*(Q:ℤ) ≤ (orientSite (!(kind i)) (corner i) z).1
  space : ∀ i, tube (nodes i) h ⊆ lane (7*Q) (!(kind i)) (corner i)
  far : ∀ i, ∀ z ∈ tube (nodes i) h, Q ≤ latticeDist 0 z + 9*h
  localize : ∀ i, ∀ x ∈ tube (nodes i) h, x ∈ boxAround 0 Q →
    latticeDist (u i) x + h ≤ 2*l
  separate : Disjoint (tube (nodes 1) h) (tube (nodes 2) h)

variable {z : Site} {R Q m h N : ℕ} {u x : Fin 5 → Site}

theorem branch_of_inside (P : Inside R m x) (near : ∀ i, z+x i ∈ boxAround (u i) h)
    (hp : 0 < h) (large : 45*h ≤ R) (sep : 1200*h < m) (far : 4*R ≤ N*(h/64)) :
    Nonempty (Branch z (4*R) m h (N+1) u) := by
  let S : Sample z (34*h) (4*R) h N u := {
    arc := fun i r => z + P.arc i r
    radial := fun i r _ le => by rw [latticeDist,add_sub_cancel_left,← sub_zero (P.arc _ _)]
                                 exact P.radial i r le
    speed := fun i r q _ rq hi => by rw [latticeDist_add_left]; exact P.speed _ _ _ rq hi
    step := fun j => max (34*h) (4*R - j*(h/64))
    start := fun i => by rw [zero_mul,Nat.sub_zero,max_eq_right (by omega),P.start]; exact near _
    low := fun _ => le_max_left _ _
    high := fun _ => by omega
    slow := fun j => by rw [Nat.succ_mul j (h/64)]; omega }
  have initial : S.step 0 = 4*R := by dsimp [S]; rw [zero_mul]; omega
  have final (i : Fin 5) : S.arc i (S.step N) = stop z h (!(kind i)) (corner i) := by
    have e : S.step N = 34*h := by dsimp [S]; omega
    rw [e]; unfold stop; dsimp [S]; rw [P.finish _ _ (by omega)]; push_cast; rfl
  have dis (i j : Fin 5) (opp : kind i ≠ kind j) :
      Disjoint (tube (S.mesh i) h) (tube (S.mesh j) h) := by
    apply S.avoid sep (B:=R) (by omega) (by omega)
    · intro r hr hi
      dsimp [S]
      rw [latticeDist_add_left]
      exact P.space _ _ opp r hr hi
    intro r q rl rh ql qh
    dsimp [S]
    rw [latticeDist_add_left,P.finish i r rh.le,P.finish j q qh.le]
    cases a : kind i <;> cases b : kind j <;> simp only [a,b] at opp <;>
      first | contradiction | (cases corner i <;> cases corner j <;>
        simp [latticeDist,siteRadius,orientSite] <;> omega)
  refine ⟨⟨⟨S.mesh,S.length,dis⟩,fun i => (final i) ▸ S.way i,?_,?_,?_,?_⟩⟩
  · intro i
    rw [← final]
    exact S.member _ _ le_rfl
  · intro i q hq
    obtain ⟨r,rr,hr,_,lr,ur⟩ := S.coords hq
    exact ⟨show latticeDist z q ≤ 4*R+9*h by omega,show ¬ latticeDist z q ≤ h by omega⟩
  · exact fun _ _ hit le => S.localized (by omega) hit (.inr ⟨initial,le⟩)
  intro i y hy
  apply disjoint_left.mpr
  rintro q hq ⟨nearY,short⟩
  obtain ⟨r,rr,_,d,_,lo⟩ := S.coords hq
  have dy : latticeDist z y ≤ h := hy
  have d0 := latticeDist_triangle z y q
  have small : r ≤ R := by omega
  change latticeDist (z + P.arc i r) q ≤ _ at d
  rw [P.finish _ _ small] at d
  cases a : kind i <;> cases b : corner i <;>
    simp [a,b,latticeDist,siteRadius,orientSite] at d dy short <;> omega

theorem rays_of_outside (P : Outside Q m x) (near : ∀ i, x i ∈ boxAround (u i) h)
    (large : 10*h < Q) (sep : 1200*h < m) (far : 12*Q ≤ N*(h/64)) :
    Nonempty (Rays Q m h (N+1) u) := by
  let S : Sample 0 Q (12*Q) h N u := {
    arc := P.arc
    radial := fun i r le _ => P.radial i r le
    speed := fun i r q le rq _ => P.speed _ _ _ le rq
    step := fun j => min (12*Q) (Q + j*(h/64))
    start := fun i => by rw [zero_mul,add_zero,min_eq_right (by omega),P.start]; exact near _
    low := fun _ => by omega
    high := fun _ => min_le_left _ _
    slow := fun j => by rw [Nat.succ_mul j (h/64)]; omega }
  have initial : S.step 0 = Q := by dsimp [S]; rw [zero_mul]; omega
  have final : S.step N = 12*Q := by dsimp [S]; omega
  have dis (i j : Fin 5) (diff : i ≠ j) : Disjoint (tube (S.mesh i) h) (tube (S.mesh j) h) :=
    S.avoid sep (B:=Q) le_rfl (by omega) (fun r hr _ => P.space _ _ diff r hr) (by intros; omega)
  refine ⟨⟨⟨S.mesh,S.length,fun i j opp => dis _ _ (ne_of_apply_ne kind opp)⟩,
    fun i => S.arc i (S.step N),S.way,?_,?_,?_,?_,dis 1 2 (by decide)⟩⟩
  · intro i q hq
    have d : latticeDist (P.arc i (S.step N)) q ≤ h := hq
    rw [final,←latticeDist_orientSite (!(kind i)) (corner i),P.finish _ _ (by omega),
      orientSite_involutive] at d
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at d
    omega
  · intro i q hq
    obtain ⟨r,rr,_,d,hi,lo⟩ := S.coords hq
    have nz : q ≠ 0 := by intro e; rw [e,latticeDist_self] at lo; omega
    refine ⟨nz,?_⟩
    by_cases small : r < 6*Q
    · rw [latticeDist,sub_zero,←siteRadius_orientSite (!(kind i)) (corner i),siteRadius] at hi
      omega
    change latticeDist (P.arc i r) q ≤ _ at d
    rw [←latticeDist_orientSite (!(kind i)) (corner i),P.finish _ _ (by omega),orientSite_involutive] at d
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at d
    split_ifs at d <;> omega
  · intro i q hit
    obtain ⟨_,rr,_,_,_,lo⟩ := S.coords hit
    omega
  exact fun _ _ hit le => S.localized (by omega) hit (.inl ⟨initial,le⟩)

#print axioms branch_of_inside
#print axioms rays_of_outside
end KiwiLean.R404.Triangular.Five
