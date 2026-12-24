import KiwiLean.R404.HalfDefect

/-! Localise straight-cut collisions without fixing the direction
or the colours of the two incoming walks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {c : Site} {h r : ℕ} {ω : Config} {s t : Bool}

def collision (c : Site) (h r : ℕ) :=
  ⋃ s : Bool, ⋃ t : Bool, orientConfig s t ⁻¹' defect (orientSite s t c) h r

theorem collision_reads : ReadsSites (boxAround c r) (collision c h r) := by
  intro ν η e
  simp only [collision,mem_iUnion,mem_preimage]
  apply exists_congr
  intro s
  apply exists_congr
  intro t
  apply defect_reads
  intro z hz
  have d := latticeDist_orientSite s t c (orientSite s t z)
  rw [orientSite_involutive] at d
  exact e _ (d ▸ (show latticeDist (orientSite s t c) z ≤ r from hz) :
    latticeDist c (orientSite s t z) ≤ r)

theorem collision_bound {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : Site) (h r : ℕ), N ≤ h → K*h < r →
      (r:ℝ) * (siteLaw critical).real (collision c h r) ≤ ε*h := by
  obtain ⟨K,kp,N,np,price⟩ := defect_bound (ε:=ε/4) (by positivity)
  refine ⟨K,kp,N,np,?_⟩
  intro c h r hp size
  let E s t := orientConfig s t ⁻¹' defect (orientSite s t c) h r
  let μ := siteLaw critical
  have cost (s t : Bool) : (r:ℝ) * μ.real (E s t) ≤ ε/4*h := by
    have mp := measurePreserving_orientConfig s t critical
    have rd := (defect_reads (h:=h)).measurableSet (finite_boxAround (orientSite s t c) r)
    unfold E μ
    rw [mp.measureReal_preimage rd.nullMeasurableSet]
    exact price _ _ _ hp size
  have eq : collision c h r = (E false false ∪ E false true) ∪ (E true false ∪ E true true) := by
    ext ν
    simp only [collision,E,mem_iUnion,mem_union,Bool.exists_bool]
  rw [eq]
  have pay := (measureReal_union_le (μ:=μ) (E false false ∪ E false true)
    (E true false ∪ E true true)).trans (add_le_add (measureReal_union_le ..) (measureReal_union_le ..))
  apply (mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α:=ℝ) r)).trans
  linarith only [cost false false,cost false true,cost true false,cost true true]

def above (s t : Bool) (c z : Site) := (orientSite s t c).2 ≤ (orientSite s t z).2

private theorem uphill {V : Set Site} {x y : Site} {ν : Config}
    (a : x ∈ boxAround c h) (b : y ∉ boxAround c r) (w : Walk V x y) (size : h ≤ r)
    (high : ∀ z ∈ V, z ∈ boxAround c r → above s t c z)
    (col : ∀ z ∈ V, ν (orientSite s t z) = true) :
    ColorForces (orientSite s t '' V) ν (reach (orientSite s t c) h r) := by
  obtain ⟨u,hu,W⟩ := walk_first_hit_radius_prefix w
    (show x ∈ boxAround c r from (show latticeDist c x ≤ h from a).trans size) b
  intro η e
  refine ⟨orientSite s t x,show latticeDist _ _ ≤ h by rw [latticeDist_orientSite]; exact a,
    by simp,orientSite s t u,(latticeDist_orientSite ..).trans hu,W.orient_of_mapsTo s t ?_⟩
  intro z hz
  exact ⟨(e (mem_image_of_mem _ hz.1)).trans (col _ hz.1),high _ hz.1 hz.2,
    show latticeDist _ _ ≤ r by rw [latticeDist_orientSite]; exact hz.2⟩

private theorem forward {V : Set Site} {x y : Site} {ν : Config}
    (a : x ∈ boxAround c h) (b : y ∉ boxAround c r) (w : Walk V x y) (size : h ≤ r)
    (col : ∀ z ∈ V, ν (orientSite s t z) = true) :
    ColorForces (orientSite s t '' V) ν (anywhere (orientSite s t c) h r) := by
  obtain ⟨u,hu,W⟩ := walk_first_hit_radius_prefix w
    (show x ∈ boxAround c r from (show latticeDist c x ≤ h from a).trans size) b
  intro η e
  refine ⟨orientSite s t x,show latticeDist _ _ ≤ h by rw [latticeDist_orientSite]; exact a,
    orientSite s t u,(latticeDist_orientSite ..).trans hu,W.orient_of_mapsTo s t ?_⟩
  intro z hz
  exact ⟨(e (mem_image_of_mem _ hz.1)).trans (col _ hz.1),
    show latticeDist _ _ ≤ r by rw [latticeDist_orientSite]; exact hz.2⟩

private theorem white {A B C : Set Site} {ν : Config} {x y z a b d : Site}
    (size : h ≤ r) (ha : x ∈ boxAround c h) (hb : y ∈ boxAround c h) (hd : z ∈ boxAround c h)
    (fa : a ∉ boxAround c r) (fb : b ∉ boxAround c r) (fd : d ∉ boxAround c r)
    (wa : Walk A x a) (wb : Walk B y b) (wd : Walk C z d)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (up : ∀ u ∈ A, u ∈ boxAround c r → above s t c u)
    (high : ∀ u ∈ B, u ∈ boxAround c r → above s t c u)
    (ca : ∀ u ∈ A, ν (orientSite s t u) = true)
    (cb : ∀ u ∈ B, ν (orientSite s t u) = true ∨
      ∀ v ∈ B, ν (orientSite s t v) = false)
    (cd : ∀ u ∈ C, ν (orientSite s t u) = true) :
    ν ∈ whiteDefect (orientSite s t c) h r := by
  let f := orientSite s t
  have dis {U V : Set Site} (off : Disjoint U V) : Disjoint (f '' U) (f '' V) := by
    apply disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨u,hu,e⟩
    exact disjoint_left.mp off ((orientSite_involutive s t).injective e |>.symm ▸ hv) hu
  have first := uphill ha fa wa size up ca
  have last := forward hd fd wd size cd
  by_cases same : ∀ u ∈ B, ν (orientSite s t u) = true
  · have second := uphill hb fb wb size high same
    right
    refine ⟨(f '' A) ∪ (f '' B),_,Disjoint.union_left (dis ac) (dis bc),?_,last⟩
    intro η he
    refine ⟨_,_,dis ab,fun _ e => first (e.trans (he.mono subset_union_left)),
      fun _ e => second (e.trans (he.mono subset_union_right))⟩
  push Not at same
  obtain ⟨u,hu,fail⟩ := same
  have other := (cb u hu).resolve_left fail
  left
  exact ⟨⟨_,_,dis ac,first,last⟩,uphill (ν:=flipColors ν) hb fb wb size high
    (fun z hz => by simp [flipColors,other _ hz]) (eqOn_refl _ _)⟩

theorem collide {A B C : Set Site} {x y z a b d : Site} {i j : Bool}
    (size : h ≤ r) (ha : x ∈ boxAround c h) (hb : y ∈ boxAround c h) (hd : z ∈ boxAround c h)
    (fa : a ∉ boxAround c r) (fb : b ∉ boxAround c r) (fd : d ∉ boxAround c r)
    (wa : Walk A x a) (wb : Walk B y b) (wd : Walk C z d)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (up : ∀ u ∈ A, u ∈ boxAround c r → above s t c u)
    (high : ∀ u ∈ B, u ∈ boxAround c r → above s t c u)
    (ca : ∀ u ∈ A, ω u = i) (cb : ∀ u ∈ B, ω u = j) (cd : ∀ u ∈ C, ω u = i) :
    ω ∈ collision c h r := by
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,?_⟩⟩
  cases i
  · right
    refine white (ν:=flipColors (orientConfig s t ω)) size ha hb hd fa fb fd wa wb wd ab ac bc
      up high (fun u h => by simp [flipColors,orientConfig,orientSite_involutive s t _,ca u h]) ?_
      (fun u h => by simp [flipColors,orientConfig,orientSite_involutive s t _,cd u h])
    intro u hu
    cases j
    · exact .inl (by simp [flipColors,orientConfig,orientSite_involutive s t _,cb _ hu])
    exact .inr (fun z hz => by simp [flipColors,orientConfig,orientSite_involutive s t _,cb _ hz])
  left
  refine white (ν:=orientConfig s t ω) size ha hb hd fa fb fd wa wb wd ab ac bc
    up high (fun u h => by simp [orientConfig,orientSite_involutive s t _,ca u h]) ?_
    (fun u h => by simp [orientConfig,orientSite_involutive s t _,cd u h])
  intro u hu
  cases j
  · exact .inr (fun z hz => by simp [orientConfig,orientSite_involutive s t _,cb _ hz])
  exact .inl (by simp [orientConfig,orientSite_involutive s t _,cb _ hu])

#print axioms collision_bound
#print axioms collide
end KiwiLean.R404.Triangular.Shore
