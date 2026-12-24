import KiwiLean.R404.FiveRoutes

/-! Crop the five extended traces at the faces of the selected square.
The two disjoint continuations to the right stay disjoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {R Q m l h N : ℕ} {u : Fin 5 → Site} {z : Site} {ω : Config}

def NearMiddle (Q : ℕ) (z : Site) : Prop :=
  (8*(Q:ℤ) ≤ z.1 ∧ z.1 ≤ 9*(Q:ℤ)) ∧ (8*(Q:ℤ) ≤ z.2 ∧ z.2 ≤ 9*(Q:ℤ))

theorem NearMiddle.board (near : NearMiddle Q z) (le : R ≤ 7*Q) :
    boxAround z R ⊆ axisRectangle 0 0 (16*Q) (16*Q) := by
  unfold NearMiddle at near
  rw [boxAround_eq_prod]
  intro x hx
  simp only [axisRectangle,mem_prod,mem_Icc] at hx ⊢
  omega

private theorem crop (near : NearMiddle Q z) {U : Set Site} {s t : Bool} {a b : Site}
    (inside : U ⊆ lane (7*Q) s t) (path : Walk U a b) (low : latticeDist 0 a < 7*Q)
    (last : 10*(Q:ℤ) ≤ (orientSite s t b).1) :
    ∃ x, face (16*Q) s t (z+x) ∧ Walk (U ∩ {q | z+q ∈ axisRectangle 0 0 (16*Q) (16*Q)}) a x := by
  let W := if t then (if s then z.2 else z.1) else 16*(Q:ℤ) - (if s then z.2 else z.1)
  unfold NearMiddle at near
  have bound : 7*(Q:ℤ) ≤ W ∧ W ≤ 9*(Q:ℤ) := by unfold W; split_ifs <;> omega
  let D := {q | (orientSite s t q).1 < W}
  have start : a ∈ D := by
    rw [latticeDist,sub_zero,← siteRadius_orientSite s t,siteRadius] at low
    change (orientSite s t a).1 < W
    omega
  rcases path.stay_or_first_exit start with through | ⟨x,y,before,step,inU,out⟩
  · have : (orientSite s t b).1 < W := through.target_mem.2
    omega
  have lx : (orientSite s t x).1 < W := before.target_mem.2
  have ly : ¬(orientSite s t y).1 < W := out
  have adj := adjacent_first_le (adjacent_orientSite step s t)
  have eq : (orientSite s t y).1 = W := by omega
  have sub {q : Site} (hq : q ∈ U) (le : (orientSite s t q).1 ≤ W) :
      z+q ∈ axisRectangle 0 0 (16*Q) (16*Q) := by
    obtain ⟨_,first,second⟩ := inside hq
    simp only [axisRectangle,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add]
    cases s <;> cases t <;> simp [W,orientSite] at first second le ⊢ <;> omega
  refine ⟨y,?_,(before.mono (V:=U ∩ {q | z+q ∈ axisRectangle 0 0 (16*Q) (16*Q)})
    (fun _ hz => ⟨hz.1,sub hz.1 (le_of_lt hz.2)⟩)).tail step ⟨inU,sub inU eq.le⟩⟩
  cases s <;> cases t <;> simp [face,W,orientSite] at eq ⊢ <;> omega

private theorem abs_shift (z x : Site) : latticeDist z (z+x) = latticeDist 0 x := by
  simpa only [add_zero] using latticeDist_add_left z 0 x

namespace Fan
variable (F : Fan R Q m l h u ω) (P : Rays Q l h N u)

private def stretch (i : Fin 5) := F.trace i ∪ tube (P.nodes i) h

theorem distinct {i j : Fin 5} (diff : i ≠ j) : Disjoint (tube (P.nodes i) h) (F.trace j) := by
  refine disjoint_left.mpr ?_
  intro x hx h'
  have sep := F.spread i j diff x h'
  have le := P.localize i x hx (F.sub j h')
  have d := latticeDist_triangle (F.tip i) (u i) x
  rw [latticeDist_comm _ (u _)] at d
  have dx : latticeDist (u i) (F.tip i) ≤ h := F.mark i
  omega

theorem maintain : P.maintains (fan R Q m l h u) := by
  rintro ω ν s ⟨A⟩ up same
  refine ⟨{ A with pure := ?_ }⟩
  intro i x hx
  by_cases live : x ∈ tube (P.pool s) h
  · obtain ⟨j,col,inT⟩ := P.mem_pool.mp live
    have eq : j = i := by
      by_contra diff
      exact disjoint_left.mp (A.distinct P diff) inT hx
    subst j
    rw [col]
    exact up x ((A.pure i x hx).trans col)
  exact (same live).symm.trans (A.pure i x hx)

include F P

private theorem complete (near : NearMiddle Q z) (rp : 1 ≤ R) (gap : 4*R ≤ Q)
    (small : 40*h ≤ Q) (hp : 3 ≤ h) (i : Fin 5)
    (ok : paint (!(kind i)) ω ∈ linked (P.nodes i) h) :
    ∃ x, face (16*Q) (!(kind i)) (corner i) (z+x) ∧
      Walk ((openSites (paint (!(kind i)) ω) ∩ F.stretch P i) ∩
        {q | z+q ∈ axisRectangle 0 0 (16*Q) (16*Q)}) (F.src i) x := by
  have allowed : F.trace i ⊆ openSites (paint (!(kind i)) ω) ∩ F.stretch P i := by
    intro q hq
    refine ⟨?_,.inl hq⟩
    change paint _ _ _ = true
    cases e : kind i <;> simp [paint,flipColors,F.pure i q hq,e]
  have away : F.src i ∉ tube (P.nodes i) h := by
    intro hit
    have d := P.far i _ hit
    rw [F.rim] at d; omega
  obtain ⟨b,hb,path⟩ := linked_transfer hp (show tube (P.nodes i) h ⊆ F.stretch P i from
    subset_union_right) away (P.way i) (F.mark i) ((F.road i).mono allowed) ok
  refine crop near ?_ path (by rw [F.rim]; omega) (P.finish i b hb)
  intro q hq
  rcases hq.2 with a|a
  · have b : latticeDist 0 q ≤ Q := F.sub i a
    have nz : q ≠ 0 := by
      rintro rfl
      rcases F.outside i a with e|e
      · have d := F.rim i; rw [←e,latticeDist_self] at d; omega
      exact e (by simp [boxAround,latticeDist_self])
    rw [latticeDist,sub_zero,←siteRadius_orientSite (!(kind i)) (corner i),siteRadius] at b
    exact ⟨nz,by omega,by omega⟩
  exact P.space i a

theorem exterior_of_linked (near : NearMiddle Q z) (rp : 1 ≤ R) (gap : 4*R ≤ Q)
    (mr : 4*m ≤ R) (small : 40*h ≤ Q) (hp : 3 ≤ h)
    (ok : ∀ i, paint (!(kind i)) ω ∈ linked (P.nodes i) h) :
    shiftConfig (-z) ω ∈ exterior5 (16*Q) z R m := by
  choose x side path using fun i => F.complete P near rp gap small hp i (ok i)
  let V i := (openSites (paint (!(kind i)) ω) ∩ F.stretch P i) ∩
    {q | z+q ∈ axisRectangle 0 0 (16*Q) (16*Q)}
  let U i := (fun w => z+w) '' V i
  let hit i := z+F.src i
  refine ⟨⟨U,fun i => z+x i,hit,side,fun i => (abs_shift z _).trans (F.rim _),
    ?_,?_,?_,?_,?_,?_⟩⟩
  · rintro i _ ⟨q,hq,rfl⟩
    exact hq.2
  · rintro i _ ⟨q,hq,rfl⟩
    have col : paint (!(kind i)) ω q = true := hq.1.1
    change ω (-z + (z+q)) = kind i
    rw [neg_add_cancel_left]
    cases e : kind i <;> simpa [e,paint,flipColors] using col
  · rintro i _ ⟨q,hq,rfl⟩
    by_cases same : q = F.src i
    · exact .inl (congrArg (z+·) same)
    right
    change ¬latticeDist z (z+q) ≤ R
    rw [abs_shift]
    rcases hq.1.2 with a|a
    · exact (F.outside _ a).resolve_left same
    have := P.far _ _ a
    omega
  · intro i
    exact (path i).symm.add_left z (fun _ hz => mem_image_of_mem _ hz)
  · rintro i j diff _ ⟨q,hq,rfl⟩ low _ ⟨v,hv,rfl⟩
    rw [abs_shift] at low
    rw [latticeDist_add_left]
    have traced : q ∈ F.trace i := hq.1.2.resolve_right fun h =>
      (P.far _ _ h).not_gt (by omega)
    rcases hv.1.2 with a|a
    · exact F.apart _ _ diff q traced low v a
    have := P.far _ _ a
    have := latticeDist_triangle 0 q v
    omega
  apply disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ ⟨y,hy,e⟩
  have eq := add_left_cancel e
  subst y
  have dis : Disjoint (F.stretch P 1) (F.stretch P 2) :=
    Disjoint.union_left (Disjoint.union_right (F.disjoint (by decide)) (F.distinct P (by decide)).symm)
      (Disjoint.union_right (F.distinct P (by decide)) P.separate)
  exact disjoint_left.mp dis hq.1.2 hy.1.2

end Fan
#print axioms Fan.exterior_of_linked
end KiwiLean.R404.Triangular.Five
