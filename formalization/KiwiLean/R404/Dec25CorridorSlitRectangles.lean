import KiwiLean.R404.TriangularReservoirScale

/-! No continuum theorem on multiply connected domains is needed to read a
terminal room of a rectangular subdivision away from polygonal vertices.
Clipping a sufficiently small axis-aligned room against any finite list
of rectangular holes leaves one literal axis-aligned rectangle (possibly
empty), not a union of several pieces. Boundaries use exact integer
inequalities, including the first admissible lattice layer next to a hole. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set

structure Rect where
  xlo : ℤ
  xhi : ℤ
  ylo : ℤ
  yhi : ℤ

def Rect.sites (u : Rect) : Set Site :=
  {z | u.xlo≤z.1 ∧ z.1≤u.xhi ∧ u.ylo≤z.2 ∧ z.2≤u.yhi}

def Rect.inside (v u : Rect) : Prop :=
  u.xlo≤v.xlo ∧ v.xhi≤u.xhi ∧ u.ylo≤v.ylo ∧ v.yhi≤u.yhi

def Rect.smallFor (u h : Rect) : Prop :=
  u.xhi-u.xlo≤h.xhi-h.xlo ∧ u.yhi-u.ylo≤h.yhi-h.ylo

def Rect.corner (h : Rect) (b c : Bool) : Site :=
  (if b then h.xhi else h.xlo, if c then h.yhi else h.ylo)

def Rect.box (c : Site) (r : ℕ) : Rect := ⟨c.1-r,c.1+r,c.2-r,c.2+r⟩

theorem Rect.box_sites (c : Site) (r : ℕ) : (Rect.box c r).sites = boxAround c r := by
  ext z
  rw [boxAround_eq_prod]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

theorem Rect.inside_sub {u v : Rect} (h : v.inside u) : v.sites ⊆ u.sites := by
  rintro z ⟨a,b,c,d⟩
  obtain ⟨a',b',c',d'⟩:=h
  exact ⟨a'.trans a,b.trans b',c'.trans c,d.trans d'⟩

private theorem covers_projection {u h : Rect} {z : Site} (uz : z∈u.sites) (hz : z∈h.sites)
    (miss : ∀ b c, h.corner b c ∉u.sites) :
    (h.xlo≤u.xlo ∧ u.xhi≤h.xhi) ∨ (h.ylo≤u.ylo ∧ u.yhi≤h.yhi) := by
  obtain ⟨ux,vx,uy,vy⟩:=uz
  obtain ⟨hx,kx,hy,ky⟩:=hz
  by_contra! contra
  rcases contra with ⟨nx,ny⟩
  have xcut : ∃ b : Bool, u.xlo≤(if b then h.xhi else h.xlo) ∧ (if b then h.xhi else h.xlo)≤u.xhi := by
    by_cases c:h.xlo≤u.xlo
    · exact ⟨true,by simp;omega,by simp;omega⟩
    · exact ⟨false,by simp;omega,by simp;omega⟩
  have ycut : ∃ b : Bool, u.ylo≤(if b then h.yhi else h.ylo) ∧ (if b then h.yhi else h.ylo)≤u.yhi := by
    by_cases c:h.ylo≤u.ylo
    · exact ⟨true,by simp;omega,by simp;omega⟩
    · exact ⟨false,by simp;omega,by simp;omega⟩
  obtain ⟨b,lx,rx⟩:=xcut
  obtain ⟨c,ly,ry⟩:=ycut
  exact miss b c ⟨lx,rx,ly,ry⟩

theorem cut_rectangle (u h : Rect) (small : u.smallFor h) (miss : ∀b c,h.corner b c∉u.sites) :
    ∃v : Rect,v.inside u ∧ v.sites=u.sites \ h.sites := by
  by_cases cross : ∃z,z∈u.sites ∧ z∈h.sites
  · obtain ⟨z,zu,zh⟩:=cross
    obtain ⟨xw,yw⟩:=small
    rcases covers_projection zu zh miss with ⟨l,r⟩|⟨l,r⟩
    · by_cases bot:u.ylo<h.ylo
      · refine ⟨{u with yhi:=min u.yhi (h.ylo-1)},⟨le_rfl,le_rfl,le_rfl,min_le_left ..⟩,?_⟩
        ext t; simp only [Rect.sites,Set.mem_ofPred_eq,mem_sdiff,le_min_iff]; omega
      · refine ⟨{u with ylo:=max u.ylo (h.yhi+1)},⟨le_rfl,le_rfl,le_max_left ..,le_rfl⟩,?_⟩
        ext t; simp only [Rect.sites,Set.mem_ofPred_eq,mem_sdiff,max_le_iff]; omega
    · by_cases left:u.xlo<h.xlo
      · refine ⟨{u with xhi:=min u.xhi (h.xlo-1)},⟨le_rfl,min_le_left ..,le_rfl,le_rfl⟩,?_⟩
        ext t; simp only [Rect.sites,Set.mem_ofPred_eq,mem_sdiff,le_min_iff]; omega
      · refine ⟨{u with xlo:=max u.xlo (h.xhi+1)},⟨le_max_left ..,le_rfl,le_rfl,le_rfl⟩,?_⟩
        ext t; simp only [Rect.sites,Set.mem_ofPred_eq,mem_sdiff,max_le_iff]; omega
  · refine ⟨u,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,?_⟩
    exact Set.Subset.antisymm (fun z hz=>⟨hz,fun hh=>cross ⟨z,hz,hh⟩⟩) sdiff_subset

/-- The subroom need not miss an entire obstacle: it may run right up to a
hole's straight wall, and distinct holes need not be pairwise disjoint. -/
theorem clipped_room (u : Rect) (holes : List Rect)
    (small : ∀h∈holes,u.smallFor h)
    (miss : ∀h∈holes,∀b c,h.corner b c∉u.sites) :
    ∃v : Rect,v.inside u ∧ v.sites={x∈u.sites | ∀h∈holes,x∉h.sites} := by
  induction holes generalizing u with
  | nil =>
    exact ⟨u,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,by ext x; simp⟩
  | cons h hs ih =>
    obtain ⟨v,vin,veq⟩:=cut_rectangle u h (small h (by simp)) (miss h (by simp))
    have subv:=Rect.inside_sub vin
    obtain ⟨a,b,c,d⟩:=vin
    have sc : ∀q∈hs,v.smallFor q := by
      intro q hq; obtain ⟨sx,sy⟩:=small q (by simp [hq])
      exact ⟨by omega,by omega⟩
    have nc : ∀q∈hs,∀b c,q.corner b c∉v.sites :=
      fun q hq b c x=>miss q (by simp [hq]) b c (subv x)
    obtain ⟨w,⟨aw,bw,cw,dw⟩,weq⟩:=ih v sc nc
    refine ⟨w,⟨a.trans aw,bw.trans b,c.trans cw,dw.trans d⟩,?_⟩
    rw [weq,veq]
    ext x; simp only [Set.mem_ofPred_eq,mem_sdiff,List.mem_cons,forall_eq_or_imp]; tauto

#print axioms cut_rectangle
#print axioms clipped_room
#print axioms Rect.box_sites
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
