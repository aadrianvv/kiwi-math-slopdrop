import KiwiLean.R404.MonotoneSwapBK
import KiwiLean.R398.HalfRingBoxArm

/-! Half-plane arms. A short simple path with both ends far away that
visits the starting patch supplies a spare arm, even if an existing
long arm intersects both of its halves. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors)
open scoped Classical

def area (c : Site) (r : ℕ) : Set Site :=
  {z | c.2 ≤ z.2} ∩ boxAround c r

def reach (c : Site) (h r : ℕ) (foot : Bool := false) : Set Config :=
  {ω | ∃ a ∈ boxAround c h, (foot = true → a.2 = c.2) ∧ ∃ b,
    latticeDist c b = r ∧ Walk (openSites ω ∩ area c r) a b}

def both (c : Site) (h r : ℕ) (foot : Bool := false) : Set Config :=
  reach c h r foot ∩ (flipColors ⁻¹' reach c h r foot)

variable {c : Site} {h H r : ℕ} {ω : Config} {foot : Bool}

theorem reach_reads : ReadsColors (boxAround c r) (reach c h r foot) := by
  have move {ω ν : Config} (e : EqOn ω ν (boxAround c r))
      (yes : ω ∈ reach c h r foot) : ν ∈ reach c h r foot := by
    obtain ⟨a,ha,low,b,hb,w⟩ := yes
    exact ⟨a,ha,low,b,hb,w.mono (fun _ hz => And.intro ((e hz.2.2).symm.trans hz.1) hz.2)⟩
  exact fun _ _ e => ⟨move e,move e.symm⟩

theorem reach_inc : IncreasingColors (reach c h r foot) := by
  rintro ω ν ⟨a,ha,low,b,hb,w⟩ up
  exact ⟨a,ha,low,b,hb,w.mono (fun z hz => And.intro (up z hz.1) hz.2)⟩

theorem dark_reads {U : Set Site} {A : Set Config} (rd : ReadsColors U A) :
    ReadsColors U (flipColors ⁻¹' A) := by
  intro ω ν e
  exact rd (ω:=flipColors ω) (ω':=flipColors ν) (fun _ hz => congrArg Bool.not (e hz))

theorem dark_dec {A : Set Config} (inc : IncreasingColors A) : DownwardColors (flipColors ⁻¹' A) := by
  intro ω ν h up
  apply inc h
  intro i hi
  change (!ω i) = true at hi
  change (!ν i) = true
  cases e : ν i
  · rfl
  rw [up i e] at hi
  contradiction

theorem both_measurable (c : Site) (h r : ℕ) (foot : Bool) : MeasurableSet (both c h r foot) :=
  ((reach_reads (h:=h) (foot:=foot)).measurableSet (finite_boxAround c r)).inter
    ((dark_reads reach_reads).measurableSet (finite_boxAround c r))

theorem reach_small {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ c h r, 20 ≤ h → K*h < r →
      (siteLaw critical).real (reach c h r) ≤ ε := by
  obtain ⟨K,kp,S⟩ := critical_boxArm_small ε pos
  refine ⟨K,kp,fun c h r hp size => le_trans (measureReal_mono (s₂:=BoxArm c h (K*h)) ?_) (S c h (K*h) hp le_rfl)⟩
  rintro ω ⟨a,ha,_,b,hb,w⟩
  exact ⟨a,ha,b,not_le.mpr (hb.symm ▸ size),w.mono inter_subset_left⟩

theorem reach_forced {a b : Site} {U : Set Site} (ha : a ∈ boxAround c h)
    (hb : latticeDist c b = r) (sub : U ⊆ openSites ω ∩ area c r)
    (w : Walk U a b) : ColorForces U ω (reach c h r) := by
  intro ν e
  exact ⟨a,ha,by simp,b,hb,w.mono (fun _ hz => And.intro ((e hz).trans (sub hz).1) (sub hz).2)⟩

private structure Branch (ω : Config) (c z : Site) (H : ℕ) (U : Set Site) : Prop where
  inside : U ⊆ openSites ω ∩ area c H
  connect : ∀ x ∈ U, Walk U z x
  endpt : ∃ x ∈ U, latticeDist c x = H

private theorem branch {U : Set Site} {x z : Site}
    (inside : U ∩ boxAround c H ⊆ openSites ω ∩ area c H)
    (small : z ∈ boxAround c H) (far : x ∉ boxAround c H) (w : Walk U z x) :
    ∃ V ⊆ U, Branch ω c z H V := by
  obtain ⟨b,hb,W⟩ := walk_first_hit_radius_prefix w small far
  let V := {v | Walk (U ∩ boxAround c H) z v}
  refine ⟨V,fun _ hv => (Walk.target_mem hv).1,fun _ hv => inside (Walk.target_mem hv),
    fun _ hv => ?_,b,W,hb⟩
  exact (Walk.restrict_of_component hv (V:=V) (fun _ h => h)).mono inter_subset_right

private theorem Branch.spare {z : Site} {U : Set Site} (B : Branch ω c z H U)
    (small : latticeDist c z ≤ h) (wide : h < H) :
    ColorForces (U \ {z}) ω (reach c (h+1) H) := by
  obtain ⟨x,hx,far⟩ := B.endpt
  have out : x ∈ ({z} : Set Site)ᶜ := by
    intro e
    change x = z at e
    subst x
    omega
  rcases (B.connect _ hx).symm.stay_or_first_exit out with W | ⟨u,v,w,e,_,hv⟩
  · exact ((Walk.target_mem W).2 rfl).elim
  have eq : v = z := by simpa using hv
  subst v
  have d := (latticeDist_triangle c z u).trans
    (Nat.add_le_add small (adjacent_latticeDist_le_one (adjacent_symm e)))
  exact reach_forced d far (fun _ hy => B.inside hy.1) w.symm

private theorem fork {z : Site} {U V : Set Site}
    (small : latticeDist c z ≤ h) (wide : h < H) (size : H < r)
    (L : Branch ω c z H U) (R : Branch ω c z H V)
    (common : ∀ y ∈ U, y ∈ V → y = z) (long : ω ∈ reach c h r) :
    ω ∈ disjointColorOccurrence (reach c h r) (reach c (h+1) H) := by
  obtain ⟨a,ha,_,b,hb,w⟩ := long
  let T := (openSites ω ∩ area c r) ∩ (U ∪ V)ᶜ
  have off : b ∈ (U ∪ V)ᶜ := by
    intro h
    have d : latticeDist c b ≤ H := h.elim (fun h => (L.inside h).2.2) (fun h => (R.inside h).2.2)
    omega
  have avoid : Disjoint T (V \ {z}) := disjoint_left.mpr fun _ hy hz => hy.2 (.inr hz.1)
  have join {X Y : Set Site} (P : Branch ω c z H X) (Q : Branch ω c z H Y)
      (share : ∀ y ∈ X, y ∈ Y → y = z) (outside : Disjoint T (Y \ {z}))
      {u v : Site} (path : Walk T b u) (edge : adjacent u v) (hit : v ∈ X) :
      ω ∈ disjointColorOccurrence (reach c h r) (reach c (h+1) H) := by
    have line : Walk (T ∪ X) b v :=
      (path.mono subset_union_left).tail edge (.inr hit)
    have inside : T ∪ X ⊆ openSites ω ∩ area c r := by
      apply union_subset inter_subset_left
      intro i hi
      obtain ⟨o,s,d⟩ := P.inside hi
      exact ⟨o,s,(show latticeDist c i ≤ H from d).trans size.le⟩
    refine ⟨T ∪ X,Y \ {z},disjoint_union_left.mpr ⟨outside,?_⟩,reach_forced small hb inside
      (((P.connect v hit).mono subset_union_right).trans line.symm),Q.spare small wide⟩
    exact disjoint_left.mpr fun i hi hs => hs.2 (share i hi hs.1)
  rcases w.symm.stay_or_first_exit off with W | ⟨u,v,path,edge,_,hit⟩
  · exact ⟨T,V \ {z},avoid,reach_forced ha hb inter_subset_left W.symm,R.spare small wide⟩
  rcases (show v ∈ U ∪ V from not_not.mp hit) with l | r'
  · exact join L R common avoid path edge l
  exact join R L (fun i hi hj => common i hj hi)
    (disjoint_left.mpr fun _ hy hz => hy.2 (.inl hz.1)) path edge r'

theorem spare_of_cap {a b : Site} {p : latticeWalkGraph.Walk a b}
    (wide : h < H) (size : H < r)
    (simplicity : p.IsPath) (left : a ∉ boxAround c H) (right : b ∉ boxAround c H)
    (inside : ∀ v ∈ p.support, v ∈ boxAround c H → v ∈ openSites ω ∩ area c H)
    (hit : ∃ z ∈ p.support, z ∈ boxAround c h) (long : ω ∈ reach c h r) :
    ω ∈ disjointColorOccurrence (reach c h r) (reach c (h+1) H) := by
  obtain ⟨z,hz,small⟩ := hit
  have little : z ∈ boxAround c H := (show latticeDist c z ≤ h from small).trans wide.le
  obtain ⟨k,atK,bound⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  have l := (walk_interval p (Nat.zero_le k) bound).symm
  have d := walk_interval p bound le_rfl
  rw [atK,p.getVert_zero] at l
  rw [atK,p.getVert_length] at d
  obtain ⟨U,hu,L⟩ := branch (ω:=ω) (by
    rintro v ⟨⟨i,_,rfl⟩,h⟩; exact inside _ (p.getVert_mem_support i) h) little left l
  obtain ⟨V,hv,R⟩ := branch (ω:=ω) (by
    rintro v ⟨⟨i,_,rfl⟩,h⟩; exact inside _ (p.getVert_mem_support i) h) little right d
  refine fork small wide size L R ?_ long
  intro i hi hh
  obtain ⟨s,hs,eq⟩ := hu hi
  obtain ⟨t,ht,eq'⟩ := hv hh
  have e := simplicity.getVert_injOn (hs.2.trans bound) ht.2 (eq.trans eq'.symm)
  have sk := le_antisymm hs.2 (e.symm ▸ ht.1)
  exact eq.symm.trans ((congrArg p.getVert sk).trans atK)

#print axioms spare_of_cap
end KiwiLean.R404.Triangular.Shore
