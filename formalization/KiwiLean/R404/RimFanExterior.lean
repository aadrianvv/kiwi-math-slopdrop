import KiwiLean.R404.RimFan

/-! Extend each true trace to the corresponding side of the larger
square. The four routing tubes stay away from the inner stop, so
the traces retain all the separation required for inward gluing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal Nolin.Gates Clock
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {R Q W m l h N : ℕ} {u : Fin 4 → Site} {ω : Config} {b : Bool}

def centre (W : ℕ) : Site := (W,W)

private theorem crop_at_wall {U : Set Site} {s t : Bool} {a z : Site}
    (inside : U ⊆ lane W s t) (path : Walk U a z) (low : latticeDist 0 a < W)
    (last : 4*(W:ℤ) ≤ (orientSite s t z).1) :
    ∃ x, face (2*W) s t (centre W+x) ∧ Walk (U ∩ boxAround 0 W) a x := by
  let D := {q | (orientSite s t q).1 < W}
  have near : a ∈ D := by
    have H := low
    rw [latticeDist,sub_zero,← siteRadius_orientSite s t] at H
    unfold siteRadius at H
    change (orientSite s t a).1 < W
    omega
  rcases path.stay_or_first_exit near with through | ⟨x,y,before,step,inU,out⟩
  · have : (orientSite s t z).1 < W := through.target_mem.2
    omega
  have lx : (orientSite s t x).1 < W := before.target_mem.2
  have ly : ¬(orientSite s t y).1 < W := out
  have bound := adjacent_first_le (adjacent_orientSite step s t)
  have eq : (orientSite s t y).1 = W := by omega
  have sub {q : Site} (hq : q ∈ U) (le : (orientSite s t q).1 ≤ W) : q ∈ boxAround 0 W := by
    obtain ⟨_,first,second⟩ := inside hq
    change latticeDist 0 q ≤ W
    rw [latticeDist,sub_zero,← siteRadius_orientSite s t]
    unfold siteRadius
    omega
  refine ⟨y,?_,(before.mono (V:=U ∩ boxAround 0 W) (fun _ hz =>
    ⟨hz.1,sub hz.1 (le_of_lt hz.2)⟩)).tail step ⟨inU,sub inU eq.le⟩⟩
  cases s <;> cases t <;> simp [face,centre,orientSite] at eq ⊢ <;> omega

private theorem abs_shift (z x : Site) : latticeDist z (z+x) = latticeDist 0 x := by
  simpa only [add_zero] using latticeDist_add_left z 0 x

namespace Fan
variable (F : Fan R Q m l h b u ω) (P : Routing W Q l h N b u)

include F P

theorem keep_far (gap : 4*R ≤ Q) (lm : 8*l ≤ Q) (mr : 4*m ≤ R) (qp : 1 ≤ Q)
    {s t : Bool} {z : Site} (inT : z ∈ tube (P.nodes s t) h) :
    R+3*m < latticeDist 0 z := by
  by_cases near : z ∈ boxAround 0 Q
  · obtain ⟨x,hx,edge,_⟩ := F.S.land (P.slot s t)
    have le := P.localize s t z inT near
    have d := latticeDist_triangle 0 z x
    have e := latticeDist_triangle z (u (P.slot s t)) x
    rw [latticeDist_comm z (u (P.slot s t))] at e
    have dx : latticeDist (u (P.slot s t)) x ≤ h := hx
    omega
  change ¬latticeDist 0 z ≤ Q at near
  omega

private def stretch (s t : Bool) :=
  F.trace (P.slot s t) ∪ tube (P.nodes s t) h

private theorem complete (gap : 4*R ≤ Q) (lm : 8*l ≤ Q) (mr : 4*m ≤ R)
    (qp : 1 ≤ Q) (qw : Q ≤ W) (hp : 3 ≤ h)
    (s t : Bool) (ok : paint s ω ∈ linked (P.nodes s t) h) :
    ∃ x, face (2*W) s t (centre W+x) ∧
      Walk ((openSites (paint s ω) ∩ F.stretch P s t) ∩ boxAround 0 W) (F.src (P.slot s t)) x := by
  let i := P.slot s t
  obtain ⟨x,hx,w⟩ := F.road i
  have allowed : F.trace i ⊆ openSites (paint s ω) ∩ F.stretch P s t := by
    intro z hz
    refine ⟨?_,.inl hz⟩
    have eq : ω z = !s := by
      rw [F.agree i hz,(F.S.A.colored i z (F.sub i hz)).2,F.S.first]
      exact P.colour s t
    change paint s ω z = true
    cases s <;> simp [paint,flipColors,eq]
  have away : F.src i ∉ tube (P.nodes s t) h := by
    intro hit
    have d := F.keep_far P gap lm (by omega) qp hit
    rw [F.rim] at d; omega
  obtain ⟨z,hz,path⟩ := linked_transfer hp (show tube (P.nodes s t) h ⊆ F.stretch P s t from
    subset_union_right) away (P.way s t) hx (w.mono allowed) ok
  refine crop_at_wall ?_ path (by rw [F.rim]; omega) (P.finish s t z hz)
  intro q hq
  rcases hq.2 with a|a
  · have b : latticeDist 0 q ≤ Q := F.S.inside i (F.sub i a)
    rw [latticeDist,sub_zero,← siteRadius_orientSite s t] at b
    unfold siteRadius at b
    exact ⟨(F.S.A.colored i q (F.sub i a)).1,by omega,by omega⟩
  exact P.space s t a

theorem exterior_of_linked (gap : 4*R ≤ Q) (lm : 8*l ≤ Q) (mr : 4*m ≤ R)
    (qp : 1 ≤ Q) (qw : Q ≤ W) (hp : 3 ≤ h)
    (ok : ∀ s t, paint s ω ∈ linked (P.nodes s t) h) :
    shiftConfig (-(centre W)) ω ∈ exterior (2*W) (centre W) R m := by
  choose x side path using fun s t => F.complete P gap lm mr qp qw hp s t (ok s t)
  let c := centre W
  let V s t := (openSites (paint s ω) ∩ F.stretch P s t) ∩ boxAround 0 W
  let U s t := (fun z => c+z) '' V s t
  let hit s t := c+F.src (P.slot s t)
  refine ⟨⟨U,fun s t => c+x s t,hit,side,fun s t => (abs_shift c _).trans (F.rim _),
    ?_,?_,?_,?_,?_⟩⟩
  · rintro s t _ ⟨q,hq,rfl⟩
    have d : latticeDist 0 q ≤ W := hq.2
    simp only [latticeDist,sub_zero,siteRadius] at d
    simp only [axisRectangle,mem_prod,mem_Icc,c,centre,Prod.fst_add,Prod.snd_add]
    omega
  · rintro s t _ ⟨q,hq,rfl⟩
    have col : paint s ω q = true := hq.1.1
    change ω (-c + (c+q)) = !s
    rw [neg_add_cancel_left]
    cases s <;> simpa [paint,flipColors] using col
  · rintro s t _ ⟨q,hq,rfl⟩
    by_cases same : q = F.src (P.slot s t)
    · exact .inl (congrArg (c+·) same)
    right
    change ¬latticeDist c (c+q) ≤ R
    rw [abs_shift]
    rcases hq.1.2 with a|a
    · exact (F.outside _ a).resolve_left same
    have := F.keep_far P gap lm (by omega) qp a
    omega
  · intro s t
    exact (path s t).symm.add_left c (fun _ hz => mem_image_of_mem _ hz)
  rintro s t v _ ⟨q,hq,rfl⟩ near _ ⟨z,hz,rfl⟩
  change latticeDist c (c+q) ≤ R+m at near
  rw [abs_shift] at near
  rw [latticeDist_add_left]
  have traced : q ∈ F.trace (P.slot s t) := hq.1.2.resolve_right fun h =>
    (F.keep_far P gap lm (by omega) qp h).not_ge (by omega)
  rcases hz.1.2 with a|a
  · have diff : P.slot s t ≠ P.slot (!s) v := by
      intro e
      have col := P.colour s t
      rw [e,P.colour] at col
      cases s <;> contradiction
    exact F.apart _ _ diff q traced near z a
  have := F.keep_far P gap lm (by omega) qp a
  have := latticeDist_triangle 0 q z
  omega

end Fan
#print axioms Fan.exterior_of_linked
end KiwiLean.R404.Triangular.Shore
