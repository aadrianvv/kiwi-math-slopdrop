import KiwiLean.R404.SwitchReveal
import KiwiLean.R398.HexIncidence

/-! A revealed interface in the punctured square has another boundary
edge. If its only neighbours of zero are the two initial sites, this
edge must be on the outer square. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Clock Relation
open scoped Classical

def shell (R : ℕ) := boxAround 0 R \ {0}

def faces (R : ℕ) : Finset HexFace :=
  ((Finset.Icc (-(R:ℤ)) R).product ((Finset.Icc (-(R:ℤ)) R).product
    (Finset.univ : Finset Bool))).filter (fun c => ∀ x ∈ hexFaceSites c, x ∈ shell R)

def seed (v : Bool) : CutEdge := if v then hEdge (-1) 1 else dEdge 0 0
def fstRay (v : Bool) : Site := if v then neighbor 1 else neighbor 0
def sndRay (v : Bool) : Site := if v then neighbor 2 else neighbor 1

variable {R : ℕ} {v : Bool} {ω : Config} {e : CutEdge}

theorem seed_ends (v : Bool) :
    cutEdgeStart (seed v) = sndRay v ∧ cutEdgeEnd (seed v) = fstRay v := by
  cases v <;> exact ⟨rfl,rfl⟩

private theorem seed_unique {v : Bool}
    (h : cutEdgeStart e = fstRay v ∨ cutEdgeStart e = sndRay v)
    (k : cutEdgeEnd e = fstRay v ∨ cutEdgeEnd e = sndRay v) : e = seed v := by
  rcases e with ⟨i,j,a⟩
  cases v <;> cases a <;> simp [cutEdgeStart,cutEdgeEnd,fstRay,sndRay,seed,hEdge,dEdge,neighbor] at h k ⊢ <;> omega

theorem mem_faces {c : HexFace} : c ∈ faces R ↔ ∀ x ∈ hexFaceSites c, x ∈ shell R := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,j,a⟩ := c
  have x := (h (i,j+1) (by cases a <;> simp [hexFaceSites,faceSites])).1
  have y := (h (i+1,j) (by cases a <;> simp [hexFaceSites,faceSites])).1
  simp only [boxAround_eq_prod,mem_prod,mem_Icc,Prod.fst_zero,Prod.snd_zero] at x y
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ?_,Finset.mem_univ _⟩⟩ <;> dsimp only <;> omega

private theorem seed_odd (rp : 2 ≤ R) (v : Bool) : hexParity (faces R) (seed v) = 1 := by
  cases v
  · rw [hexParity_odd_of_two _ (a:=(0,0,false)) (b:=(0,0,true)) rfl (by simp)]
    right
    simp [mem_faces,hexFaceSites,faceSites,shell,boxAround,latticeDist,siteRadius]
    omega
  rw [hexParity_odd_of_two _ (a:=(-1,1,false)) (b:=(-1,0,true)) rfl (by simp)]
  left
  simp [mem_faces,hexFaceSites,faceSites,shell,boxAround,latticeDist,siteRadius]
  omega

private theorem spill (odd : hexParity (faces R) e = 1) :
    e ∈ hexEdges (faces R) ∧ ∃ c ∉ faces R, e ∈ hexFaceEdges c := by
  have H {a b : HexFace} (two : hexIncident e = {a,b}) (ne : a ≠ b) :
      e ∈ hexEdges (faces R) ∧ ∃ c ∉ faces R, e ∈ hexFaceEdges c := by
    have mem (q : HexFace) (hq : q ∈ ({a,b} : Finset HexFace)) : e ∈ hexFaceEdges q :=
      mem_hexIncident_iff.mp (two.symm ▸ hq)
    have A := mem a (by simp)
    have B := mem b (by simp)
    rcases (hexParity_odd_of_two (faces R) two ne).mp odd with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨a,x,A⟩,b,y,B⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨b,x,B⟩,a,y,A⟩
  obtain ⟨x,y,d⟩ := e
  cases d
  · exact H (a:=(x,y,false)) (b:=(x,y-1,true)) rfl (by simp)
  · exact H (a:=(x,y,false)) (b:=(x-1,y,true)) rfl (by simp)
  exact H (a:=(x,y,false)) (b:=(x,y,true)) rfl (by simp)

private theorem reached {root : CutEdge} {a b : Site} (hs : cutEdgeStart root = b)
    (ht : cutEdgeEnd root = a) (h : hexRelated (faces R) (openSites ω) root e) :
    Seen (shell R) a b ω (cutEdgeStart e) ∧ Seen (shell R) a b ω (cutEdgeEnd e) := by
  induction h with
  | refl => rw [hs,ht]; exact ⟨.right,.left⟩
  | @tail d e _ step ih =>
    obtain ⟨cut,_,c,hc,din,ein⟩ := step
    have diff : ω (cutEdgeStart d) ≠ ω (cutEdgeEnd d) := by
      intro eq
      apply (isCutEdge_iff _ _).mp cut
      change ω _ = true ↔ ω _ = true
      rw [eq]
    have seen (x : Site) (hx : x ∈ hexFaceSites c) : Seen (shell R) a b ω x := by
      obtain ⟨sd,ed⟩ := edgeEndpoints_mem_faceSites din
      rcases faceSites_adjacent_or_eq sd hx with eq|u
      · exact eq ▸ ih.1
      rcases faceSites_adjacent_or_eq ed hx with eq|w
      · exact eq ▸ ih.2
      exact .add ih.1 ih.2 diff (mem_faces.mp hc x hx) u w
    obtain ⟨se,ee⟩ := edgeEndpoints_mem_faceSites ein
    exact ⟨seen _ se,seen _ ee⟩

theorem boundary_pair_at {root : CutEdge} {l d : Site}
    (ends : cutEdgeStart root = d ∧ cutEdgeEnd root = l)
    (odd : hexParity (faces R) root = 1)
    (unique : ∀ {edge : CutEdge}, (cutEdgeStart edge = l ∨ cutEdgeStart edge = d) →
      (cutEdgeEnd edge = l ∨ cutEdgeEnd edge = d) → edge = root)
    (col : ω l ≠ ω d)
    (alone : ∀ x, Seen (shell R) l d ω x →
      adjacent 0 x → x = l ∨ x = d) :
    ∃ x y, Seen (shell R) l d ω x ∧
      Seen (shell R) l d ω y ∧
      latticeDist 0 x = R ∧ latticeDist 0 y = R ∧ ω x ≠ ω y := by
  have cut : isCutEdge (openSites ω) root := by
    rw [isCutEdge_iff,ends.1,ends.2]
    change ¬ (ω _ = true ↔ ω _ = true)
    cases e : ω l <;> cases f : ω d <;> simp_all
  obtain ⟨e,he,ne,odd',cut',conn⟩ := hexInterface_other_boundary (spill odd).1 odd cut
  obtain ⟨x,y⟩ := reached ends.1 ends.2 conn
  obtain ⟨c,out,ec⟩ := (spill odd').2
  rw [mem_faces] at out
  push Not at out
  obtain ⟨p,hp,miss⟩ := out
  have inside {i : Site} (hi : i ∈ hexSites (faces R)) : i ∈ shell R := by
    obtain ⟨f,hf,used⟩ := Finset.mem_biUnion.mp hi
    exact mem_faces.mp hf i used
  have near {i : Site} (hi : i ∈ hexSites (faces R)) (ic : i ∈ hexFaceSites c) : adjacent p i :=
    (faceSites_adjacent_or_eq hp ic).resolve_left (fun eq => miss (eq.symm ▸ inside hi))
  obtain ⟨hs,ht⟩ := hexEdgeEndpoints_mem_sites he
  obtain ⟨sc,tc⟩ := edgeEndpoints_mem_faceSites ec
  have a := near hs sc
  have b := near ht tc
  have nz : p ≠ 0 := by
    intro eq
    subst p
    exact ne (unique (alone _ x a) (alone _ y b))
  have far : ¬ latticeDist 0 p ≤ R := fun h => miss ⟨h,nz⟩
  have edge {i : Site} (hi : i ∈ hexSites (faces R)) (adj : adjacent p i) : latticeDist 0 i = R := by
    have le : latticeDist 0 i ≤ R := (inside hi).1
    have := latticeDist_triangle 0 i p
    have := adjacent_latticeDist_le_one (adjacent_symm adj)
    omega
  refine ⟨_,_,x,y,edge hs a,edge ht b,?_⟩
  intro eq
  apply (isCutEdge_iff _ _).mp cut'
  change ω _ = true ↔ ω _ = true
  rw [eq]

theorem boundary_pair (rp : 2 ≤ R) (col : ω (fstRay v) ≠ ω (sndRay v))
    (alone : ∀ x, Seen (shell R) (fstRay v) (sndRay v) ω x →
      adjacent 0 x → x = fstRay v ∨ x = sndRay v) :
    ∃ x y, Seen (shell R) (fstRay v) (sndRay v) ω x ∧
      Seen (shell R) (fstRay v) (sndRay v) ω y ∧
      latticeDist 0 x = R ∧ latticeDist 0 y = R ∧ ω x ≠ ω y := by
  exact boundary_pair_at (seed_ends v) (seed_odd rp v) seed_unique col alone

#print axioms boundary_pair
end KiwiLean.R404.Triangular.Switch
