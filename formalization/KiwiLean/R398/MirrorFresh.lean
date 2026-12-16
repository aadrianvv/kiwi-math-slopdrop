import KiwiLean.R398.MirrorHex

/-! Any successful symmetric auxiliary Hex trial produces an
actual hook when the bits on the fresh sites agree. The proof
removes all artificial open sites: exit the prefix on the chosen
crosscut, then stop at the very first opposite boundary terminal. -/

namespace KiwiLean.R404.Triangular.RectangleCrossing.MirrorFrame

open Set Relation Function
open scoped ENNReal Classical
noncomputable section

variable {s : ℕ} (M : MirrorFrame s)

def original : Set Site := skewSites M.l M.seam (M.lo+2) (M.hi-2)

def fresh : Set Site := {z ∈ M.physical |
  M.seam < z.1 ∨ sitePoint z ∈ M.g.upperPlane}

def drawnPrefix : Set Site := {z |
  (z.1=M.xL ∧ z.2≤M.yL) ∨ (z ∈ M.physical ∧ z.1≤M.seam ∧ sitePoint z ∉ M.g.upperPlane)}

theorem fresh_disjoint_lower_read : Disjoint (M.original ∩ M.g.lowerSites) M.fresh :=
  Set.disjoint_left.mpr fun _ h h' => h'.2.elim ((not_lt_of_ge h.1.2.1)) h.2

private theorem right_of_sites {x : Site} (h : x ∈ M.sites)
    (a : x.1 ≠ M.xL) (b : x.1 ≠ M.xR) : x ∈ M.physical := by
  have eL : M.xL = M.l-1 := rfl
  have eR : M.xR = M.r+1 := rfl
  have l := h.1
  have r := h.2.1
  exact ⟨by omega,by omega,h.2.2⟩

private theorem ref_left_of_adj_right
    {x y : Site} (hx : x.1 ≤ M.seam) (hy : M.seam < y.1) (adj : adjacent x y) :
    x.1 = M.seam ∧ y.1 = M.seam+1 ∧ M.l ≤ (M.reflect y).1 ∧ (M.reflect y).1 < M.seam := by
  have e := adjacent_first_le adj
  have r := M.reflect_u y
  have h := M.positive
  have l : M.seam = 2*M.l := rfl
  have l₀ : M.l = (s:ℤ) := rfl
  omega

private theorem adjoining_upper_forces_crosscut {x y : Site}
    (hx : M.l ≤ x.1 ∧ x.1 ≤ M.seam) (hxU : sitePoint x ∉ M.g.upperPlane)
    (hy : sitePoint y ∈ M.g.upperPlane) (adj : adjacent x y) : x ∈ M.g.vertices := by
  by_contra hn
  have hT : sitePoint x ∉ M.g.trace := fun ht => hn ((M.g.sitePoint_mem_trace_iff_vertices x).mp ht)
  have hB : sitePoint x ∈ exteriorBand s := by
    change (s:ℝ) ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ 2*(s:ℝ)
    exact_mod_cast hx
  have hPy := M.g.upperPlane_subset hy
  have p := M.g.joinedIn_offTrace_of_edgeImage adj hB hPy.1
    (sitePoint_left_mem_edgeImage _ _) (sitePoint_right_mem_edgeImage _ _) hT hPy.2
  exact hxU (M.g.mem_upperPlane_of_joinedIn p hy)

private theorem paint_prefix_at_left {ν : Config} {z : Site} (h : z.1=M.xL) (hν : z ∈ M.paintedOpen ν) :
    z ∈ M.drawnPrefix := by
  refine Or.inl ⟨h,?_⟩
  by_contra! h'
  exact Bool.false_ne_true ((M.paint_left_false h h').symm.trans hν)

private theorem paint_goal_at_right {ν : Config} {z : Site} (h : z.1=M.xR) (hν : z ∈ M.paintedOpen ν) :
    z ∈ M.goalWire := by
  refine Or.inl ⟨h,?_⟩
  by_contra! h'
  exact Bool.false_ne_true ((M.paint_right_false h h').symm.trans hν)

private theorem left_wall_not_upper {z : Site} (h : z.1=M.l) (hy : z.2≤M.yL) :
    sitePoint z ∉ M.g.upperPlane := by
  rcases lt_or_eq_of_le hy with lt|eq
  · have hb := M.g.left_wall_below M.positive h lt
    exact fun ht => Set.disjoint_left.mp M.g.upper_lower_disjoint ht hb
  · have he : z = M.g.path 0 := Prod.ext (h.trans M.g.left.symm) eq
    exact M.g.vertices_subset_lowerSites ⟨0,he.symm⟩

private theorem goal_prefix_disjoint : Disjoint M.drawnPrefix M.goalWire := by
  apply Set.disjoint_left.mpr
  intro z h h'
  have l := M.xL_lt_l
  have r := M.r_lt_xR
  have a := M.l_seam_r
  rcases h with ⟨hl,hy⟩|⟨phys,hx,off⟩ <;> rcases h' with ⟨hr,ht⟩|⟨hu,hv⟩
  · omega
  · omega
  · have v := phys.2.1
    omega
  · exact off (M.above ⟨phys.1,hx⟩ hv)

private theorem from_prefix {ν : Config} {z : Site} (h₁ : z ∈ M.fromWire) (h₂ : z ∈ M.sites)
    (hν : z ∈ M.paintedOpen ν) : z ∈ M.drawnPrefix := by
  rcases h₁ with h₁|⟨hu,hk⟩
  · exact Or.inl h₁
  · by_cases lx : z.1=M.xL
    · exact M.paint_prefix_at_left lx hν
    · have rx : z.1 ≠ M.xR := by have a := M.l_seam_r.2; have r := M.r_lt_xR; omega
      have p := M.right_of_sites h₂ lx rx
      exact Or.inr ⟨p,hu,M.below ⟨p.1,hu⟩ hk⟩

private theorem leaving_prefix {ν : Config} {x y : Site} (hx : x ∈ M.drawnPrefix)
    (adj : adjacent x y) (hy : y ∈ M.sites) (hyOp : y ∈ M.paintedOpen ν) (hn : y ∉ M.drawnPrefix) :
    x ∈ M.g.vertices := by
  have yL : y.1 ≠ M.xL := fun he => hn (M.paint_prefix_at_left he hyOp)
  rcases hx with ⟨xl,xy⟩|⟨xP,xa,xU⟩
  · exfalso
    have hu := adjacent_first_le adj
    have e : y.1 = M.l := by
      have hl := hy.1
      have he : M.xL = M.l-1 := rfl
      omega
    have v : y.2 ≤ M.yL := by
      rcases adj with hh|hv|hd
      · omega
      · have he : M.xL=M.l-1 := rfl
        omega
      · have ha := hd.1
        have he : M.xL=M.l-1 := rfl
        omega
    have pr := M.right_of_sites hy yL (by have q := M.l_seam_r; have u := M.r_lt_xR; omega)
    exact hn (Or.inr ⟨pr,by have := M.l_seam_r; omega,M.left_wall_not_upper e v⟩)
  · by_cases ya : y.1 ≤ M.seam
    · have pr := M.right_of_sites hy yL (by have q := M.l_seam_r.2; have t := M.r_lt_xR; omega)
      have above : sitePoint y ∈ M.g.upperPlane := by
        by_contra hh
        exact hn (Or.inr ⟨pr,ya,hh⟩)
      exact M.adjoining_upper_forces_crosscut ⟨xP.1,xa⟩ xU above adj
    · have H := M.ref_left_of_adj_right xa (lt_of_not_ge ya) adj
      have ex : M.reflect x = x := Prod.ext (by rw [M.reflect_u,H.1]; omega)
        (by rw [M.reflect_v,H.1]; omega)
      have adj' := adjacent_reflectSkew M.seam adj
      change adjacent (M.reflect x) (M.reflect y) at adj'
      rw [ex] at adj'
      have above : sitePoint (M.reflect y) ∈ M.g.upperPlane := by
        by_contra hh
        have co := M.paint_false (ω := ν) (z := y) (Or.inr (Or.inr (Or.inl ⟨H.2.2.1,H.2.2.2,hh⟩)))
        exact Bool.false_ne_true (co.symm.trans hyOp)
      exact M.adjoining_upper_forces_crosscut ⟨xP.1,xa⟩ xU above adj'

private theorem open_fresh_in_physical {ω ν : Config} (same : ∀ z ∈ M.fresh, ω z=ν z)
    {z : Site} (hs : z ∈ M.sites) (hOp : z ∈ M.paintedOpen ν)
    (nx : z ∉ M.drawnPrefix) (nt : z ∉ M.goalWire) : z ∈ openSites ω ∩ M.physical := by
  have eL : z.1 ≠ M.xL := fun h => nx (M.paint_prefix_at_left h hOp)
  have eR : z.1 ≠ M.xR := fun h => nt (M.paint_goal_at_right h hOp)
  have hP := M.right_of_sites hs eL eR
  have noG : z ∉ M.forcedOpen := by
    rintro (h|h|h|h)
    · exact nx (Or.inl h)
    · exact nt (Or.inl h)
    · exact nx (Or.inr ⟨hP,h.2.1.le,h.2.2⟩)
    · exact nt (Or.inr ⟨h.1.le,h.2.2⟩)
  have noH : M.reflect z ∉ M.forcedOpen :=
    fun h => Bool.false_ne_true ((M.paint_false h).symm.trans hOp)
  have freshZ : z ∈ M.fresh := by
    refine ⟨hP,?_⟩
    by_cases h : M.seam < z.1
    · exact Or.inl h
    · exact Or.inr (by by_contra hh; exact nx (Or.inr ⟨hP,le_of_not_gt h,hh⟩))
  exact ⟨(same z freshZ).trans ((M.paint_raw noG noH).symm.trans hOp),hP⟩

private theorem paint_seam {z : Site} {ν : Config} (h : z.1=M.seam) :
    M.paint ν z = ν z := by
  have a := M.l_seam_r
  have b := M.xL_lt_l
  have c := M.r_lt_xR
  have r : (M.reflect z).1=M.seam := by rw [M.reflect_u,h]; omega
  apply M.paint_raw
  · rintro (hh|hh|hh|hh) <;> omega
  · rintro (hh|hh|hh|hh) <;> omega

private theorem trigger_goal {ω ν : Config} (same : ∀ z ∈ M.fresh, ω z=ν z)
    {x y : Site} (p : Walk (openSites ω ∩ M.physical) (M.g.path 0) x)
    (adj : adjacent x y) (hs : y ∈ M.sites) (hOp : y ∈ M.paintedOpen ν) (ht : y ∈ M.goalWire) :
    ω ∈ rightHook M.l M.seam M.r M.lo M.hi := by
  by_cases e : y.1=M.xR
  · have hstep := adjacent_first_le adj
    have hR : M.xR=M.r+1 := rfl
    have hmax := p.target_mem.2.2.1
    exact ⟨M.g.path 0,x,M.g.left,p,Or.inl (by omega)⟩
  · have h := ht.resolve_left (fun h => e h.1)
    have hL : y.1 ≠ M.xL := by have q := M.l_seam_r.1; have e := M.xL_lt_l; omega
    have hp := M.right_of_sites hs hL e
    by_cases ha : M.seam < y.1
    · exact ⟨M.g.path 0,x,M.g.left,p,Or.inr ⟨y,hp,h.1,h.2,Or.inr ⟨ha,adj⟩⟩⟩
    · have eq : y.1=M.seam := by omega
      have above := M.above ⟨hp.1,eq.le⟩ h.2
      have op : ω y = true := (same y ⟨hp,Or.inr above⟩).trans ((M.paint_seam eq).symm.trans hOp)
      exact ⟨M.g.path 0,y,M.g.left,p.tail adj ⟨op,hp⟩,Or.inr ⟨y,hp,h.1,h.2,Or.inl rfl⟩⟩

/-- Only the fresh sites of the original orbit are read after the
interface reaches the actual open crosscut. -/
theorem hook_of_trial {ω ν : Config} (openG : M.g.allOpen ω) (agree : ∀ z ∈ M.fresh, ω z=ν z)
    (h : M.trial ν) : ω ∈ rightHook M.l M.seam M.r M.lo M.hi := by
  obtain ⟨x,hx,y,hy,⟨ox,p⟩⟩ := h
  let U := openSites ω ∩ M.physical
  let H := rightHook M.l M.seam M.r M.lo M.hi
  have start : x ∈ M.drawnPrefix := M.from_prefix hx ox.2 ox.1
  have available : M.g.vertices ⊆ U := by
    intro z hz
    obtain ⟨i,rfl⟩ := hz
    have hh := (M.g.inside i).1
    have hk := M.bounds _ ⟨i,rfl⟩
    have qq := M.l_seam_r.2
    exact ⟨openG ⟨i,rfl⟩,⟨hh.1,hh.2.trans qq.le,by omega,by omega⟩⟩
  have reachable {z : Site} (hz : z ∈ M.g.vertices) : Walk U (M.g.path 0) z :=
    (M.g.vertices_connected ⟨0,rfl⟩ hz).mono available
  have advance {u v : Site} (p : Walk U (M.g.path 0) u) (adj : adjacent u v)
      (hOp : v ∈ M.paintedOpen ν ∩ M.sites) (hn : v ∉ M.drawnPrefix) :
      ω ∈ H ∨ Walk U (M.g.path 0) v := by
    by_cases ht : v ∈ M.goalWire
    · exact Or.inl (M.trigger_goal agree p adj hOp.2 hOp.1 ht)
    · exact Or.inr (p.tail adj (M.open_fresh_in_physical agree hOp.2 hOp.1 hn ht))
  have track {z : Site}
      (h : ReflTransGen (fun u v => adjacent u v ∧ v ∈ M.paintedOpen ν ∩ M.sites) x z) :
      ω ∈ H ∨ z ∈ M.drawnPrefix ∨ Walk U (M.g.path 0) z := by
    induction h with
    | refl => exact Or.inr (Or.inl start)
    | @tail u v _ he ih =>
      rcases ih with H|P|W
      · exact Or.inl H
      · by_cases hv : v ∈ M.drawnPrefix
        · exact Or.inr (Or.inl hv)
        · exact (advance (reachable (M.leaving_prefix P he.1 he.2.2 he.2.1 hv)) he.1 he.2 hv).imp_right Or.inr
      · by_cases hv : v ∈ M.drawnPrefix
        · exact Or.inr (Or.inl hv)
        · exact (advance W he.1 he.2 hv).imp_right Or.inr
  rcases track p with h|h|h
  · exact h
  · exact False.elim (Set.disjoint_left.mp M.goal_prefix_disjoint h hy)
  · rcases hy with he|⟨ha,hk⟩
    · have hh : y.1≤M.r := h.target_mem.2.2.1
      have hR := M.r_lt_xR
      exact False.elim (by omega)
    · exact ⟨M.g.path 0,y,M.g.left,h,Or.inr ⟨y,h.target_mem.2,ha,hk,Or.inl rfl⟩⟩

#print axioms hook_of_trial

end
end KiwiLean.R404.Triangular.RectangleCrossing.MirrorFrame

