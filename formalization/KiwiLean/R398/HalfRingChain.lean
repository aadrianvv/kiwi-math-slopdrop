import KiwiLean.R398.HalfRingLanding
import KiwiLean.R398.FiniteHarrisFamily

/-! A sequence of comparable squares along a conformal half-ring
links two landed annular anchor circuits. The only required probability
input is ordinary critical fixed-aspect RSW, proved separately. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
open Transform.Stop.Peel
open scoped ENNReal Classical BigOperators
noncomputable section

/-- All two-ended strip rooms are specified in physical coordinates.
Neighboring radii are comparable and centers lie much closer than
either contour's inner square. -/
structure ChainGeometry (m : ℕ) (W : Set Site) where
  center : Fin (m+1) → Site
  size : Fin (m+1) → ℕ
  size_pos : ∀ i, 0 < size i
  circle_room : ∀ i, boxAround (center i) (40*size i) ⊆ W
  link : ∀ i : Fin m, let M := max (size i.castSucc) (size i.succ)
    M ≤ 4*size i.castSucc ∧ M ≤ 4*size i.succ ∧
    latticeDist (center i.castSucc) (center i.succ) ≤ M ∧
    boxAround (center i.castSucc) (100*M) ⊆ W

namespace ChainGeometry

variable {m : ℕ} {W : Set Site} (G : ChainGeometry m W)

def M (i : Fin m) : ℕ := max (G.size i.castSucc) (G.size i.succ)

def strip (i : Fin m) : Set Site :=
  axisRectangle (G.center i.castSucc).1 (G.center i.castSucc).2 (100*G.M i) (G.M i)

def cross (i : Fin m) : Set Config :=
  horizontalRect (G.center i.castSucc).1 (G.center i.castSucc).2 (100*G.M i) (G.M i)

def contour (i : Fin (m+1)) : Set Config :=
  placedOpenCircuit (G.center i) (38*G.size i) (40*G.size i)

def tests : Set Config := (⋂ i, G.contour i) ∩ (⋂ i, G.cross i)

theorem M_pos (i : Fin m) : 0 < G.M i :=
  (G.size_pos i.castSucc).trans_le (le_max_left _ _)

private theorem rect_in_box (c : Site) (r k : ℕ) (le : k ≤ r) :
    axisRectangle c.1 c.2 r k ⊆ boxAround c r := by
  intro x hx
  rw [boxAround_eq_prod, mem_prod]
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := hx
  change (c.1-(r:ℤ) ≤ x.1 ∧ x.1 ≤ c.1+(r:ℤ)) ∧ c.2-(r:ℤ) ≤ x.2 ∧ x.2 ≤ c.2+(r:ℤ)
  exact ⟨⟨by omega,b⟩,by omega,by omega⟩

theorem strip_room (i : Fin m) : G.strip i ⊆ W :=
  (rect_in_box _ _ _ (by omega)).trans (G.link i).2.2.2

private theorem left_in_box {c l : Site} {r k : ℕ}
    (hl : l.1 = c.1) (hm : l ∈ axisRectangle c.1 c.2 r k) :
    latticeDist c l ≤ k := by
  have t := (boxAround_eq_prod c k).symm
  have h : l ∈ boxAround c k := by
    rw [← t,mem_prod]
    have h' : c.2 ≤ l.2 ∧ l.2 ≤ c.2+(k:ℤ) := hm.2
    change (c.1-(k:ℤ) ≤ l.1 ∧ l.1 ≤ c.1+(k:ℤ)) ∧ c.2-(k:ℤ) ≤ l.2 ∧ l.2 ≤ c.2+(k:ℤ)
    exact ⟨⟨by omega,by omega⟩,by omega,h'.2⟩
  exact h

private theorem right_dist {c r : Site} {w : ℕ} (hr : r.1 = c.1+(w:ℤ)) :
    w ≤ latticeDist c r := by
  change w ≤ max (r.1-c.1).natAbs (r.2-c.2).natAbs
  have h : r.1-c.1 = (w:ℤ) := by omega
  rw [h,Int.natAbs_natCast]
  exact le_max_left _ _

theorem connect_pair {ω : Config} (i : Fin m) (hω : ω ∈ G.cross i)
    {C D : LatticeCycle}
    (hC : C.Surrounds (G.center i.castSucc)) (hD : D.Surrounds (G.center i.succ))
    (Cdata : ∀ x ∈ C.vertices, 38*G.size i.castSucc < latticeDist (G.center i.castSucc) x ∧
      latticeDist (G.center i.castSucc) x ≤ 40*G.size i.castSucc ∧ x ∈ openSites ω)
    (Ddata : ∀ x ∈ D.vertices, 38*G.size i.succ < latticeDist (G.center i.succ) x ∧
      latticeDist (G.center i.succ) x ≤ 40*G.size i.succ ∧ x ∈ openSites ω)
    {u v : Site} (hu : u ∈ C.vertices) (hv : v ∈ D.vertices) :
    Walk (openSites ω ∩ W) u v := by
  obtain ⟨l,r,hl,hr,path⟩ := hω
  let c := G.center i.castSucc
  let d := G.center i.succ
  let n := G.size i.castSucc
  let k := G.size i.succ
  let M := G.M i
  have dist : latticeDist c d ≤ M := (G.link i).2.2.1
  have hc : M ≤ 4*n := (G.link i).1
  have hd : M ≤ 4*k := (G.link i).2.1
  have N : n ≤ M := le_max_left _ _
  have K : k ≤ M := le_max_right _ _
  have mp : 0 < M := G.M_pos i
  have le : latticeDist c l ≤ M := left_in_box hl path.1.2
  have le' : latticeDist d l ≤ 2*M := by
    have t := latticeDist_triangle d c l
    rw [latticeDist_comm d c] at t
    omega
  have low : 100*M ≤ latticeDist c r := right_dist hr
  have low' : 99*M ≤ latticeDist d r := by
    have t := latticeDist_triangle c d r
    omega
  have insideC := C.annular_inside_sandwich hC (fun x hx => (Cdata x hx).1) (fun x hx => (Cdata x hx).2.1)
  have insideD := D.annular_inside_sandwich hD (fun x hx => (Ddata x hx).1) (fun x hx => (Ddata x hx).2.1)
  have path' : Walk (openSites ω ∩ W) l r := path.mono (inter_subset_inter_right _ (G.strip_room i))
  have Cleft : l ∈ C.inside c := insideC.1 (show latticeDist c l ≤ 38*n by omega)
  have Dleft : l ∈ D.inside d := insideD.1 (show latticeDist d l ≤ 38*k by omega)
  have Cright : r ∉ C.inside c := fun h =>
    let e : latticeDist c r ≤ 40*n := insideC.2 h
    by omega
  have Dright : r ∉ D.inside d := fun h =>
    let e : latticeDist d r ≤ 40*k := insideD.2 h
    by omega
  obtain ⟨x,hx,L⟩ := LatticeCycle.meets_of_inside_out path' Cleft Cright
  obtain ⟨y,hy,R⟩ := LatticeCycle.meets_of_inside_out path' Dleft Dright
  have Csub : C.vertices ⊆ openSites ω ∩ W :=
    fun s hs => ⟨(Cdata s hs).2.2,G.circle_room i.castSucc (Cdata s hs).2.1⟩
  have Dsub : D.vertices ⊆ openSites ω ∩ W :=
    fun s hs => ⟨(Ddata s hs).2.2,G.circle_room i.succ (Ddata s hs).2.1⟩
  have CL := (C.vertices_connected hu hx).mono Csub
  have DR := (D.vertices_connected hy hv).mono Dsub
  exact CL.trans ((walk_reverse L).trans (R.trans DR))

theorem tests_local : SiteLocal W G.tests := by
  intro ω ν eq
  have a i := ((placedOpenCircuit_local (G.center i) (38*G.size i) (40*G.size i)).mono
    (G.circle_room i)) (ω := ω) (ν := ν) eq
  have b i := ((local_horizontalRect (G.center i.castSucc).1 (G.center i.castSucc).2
    (100*G.M i) (G.M i)).mono (G.strip_room i)) (ω := ω) (ν := ν) eq
  change (ω ∈ (⋂ i,G.contour i) ∩ (⋂ i,G.cross i)) ↔ (ν ∈ (⋂ i,G.contour i) ∩ (⋂ i,G.cross i))
  simp only [mem_inter_iff,mem_iInter]
  exact and_congr (forall_congr' a) (forall_congr' b)

theorem tests_upper : IsUpperSet G.tests := by
  intro ω ν he hw
  have h₁ : ∀ i, ω ∈ G.contour i := Set.mem_iInter.mp hw.1
  have h₂ : ∀ i, ω ∈ G.cross i := Set.mem_iInter.mp hw.2
  exact ⟨mem_iInter.mpr fun i => placedOpenCircuit_upper _ _ _ he (h₁ i),
    mem_iInter.mpr fun i => upper_horizontalRect _ _ _ _ he (h₂ i)⟩

theorem tests_lower (fin : W.Finite) {p : ℝ} (rs : StripRSW p) :
    p^(4*(m+1)+m) ≤ (siteLaw critical).real G.tests := by
  let μ := siteLaw critical
  let L := ⋂ i, G.contour i
  let R := ⋂ i, G.cross i
  have locL (i : Fin (m+1)) : SiteLocal W (G.contour i) :=
    (placedOpenCircuit_local _ _ _).mono (G.circle_room i)
  have locR (i : Fin m) : SiteLocal W (G.cross i) :=
    (local_horizontalRect _ _ _ _).mono (G.strip_room i)
  have upL (i : Fin (m+1)) : IsUpperSet (G.contour i) := placedOpenCircuit_upper _ _ _
  have upR (i : Fin m) : IsUpperSet (G.cross i) := upper_horizontalRect _ _ _ _
  have l (i : Fin (m+1)) : p^4 ≤ μ.real (G.contour i) :=
    rs.placedCircuit_lower (r := 40*G.size i) (k := G.size i) (G.center i)
      (G.size_pos i) (by have := G.size_pos i; omega) (by omega) (by have := G.size_pos i; omega) le_rfl
  have r (i : Fin m) : p ≤ μ.real (G.cross i) :=
    rs.horizontal_lower (G.M_pos i) (by have := G.M_pos i; omega) (by omega) _ _
  have ell : (p^4)^(m+1) ≤ μ.real L := by
    have := (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => pow_nonneg rs.pos.le 4)
      (fun i _ => l i)).trans (critical_harris_iInter fin locL upL)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have rho : p^m ≤ μ.real R := by
    have := (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => rs.pos.le)
      (fun i _ => r i)).trans (critical_harris_iInter fin locR upR)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have Lloc : SiteLocal W L := by
    intro ω ν he
    change (ω ∈ ⋂ i,G.contour i) ↔ (ν ∈ ⋂ i,G.contour i)
    simp only [mem_iInter]
    exact forall_congr' fun i => locL i he
  have Rloc : SiteLocal W R := by
    intro ω ν he
    change (ω ∈ ⋂ i,G.cross i) ↔ (ν ∈ ⋂ i,G.cross i)
    simp only [mem_iInter]
    exact forall_congr' fun i => locR i he
  have Lup : IsUpperSet L := by
    intro ω ν ord hω
    exact mem_iInter.mpr fun i => upL i ord (mem_iInter.mp hω i)
  have Rup : IsUpperSet R := by
    intro ω ν ord hω
    exact mem_iInter.mpr fun i => upR i ord (mem_iInter.mp hω i)
  have harris : μ.real L * μ.real R ≤ μ.real (L ∩ R) :=
    critical_harris fin fin Lup Rup Lloc Rloc
  rw [pow_add,pow_mul]
  exact (mul_le_mul ell rho (pow_nonneg rs.pos.le _) measureReal_nonneg).trans harris

end ChainGeometry

#print axioms ChainGeometry.connect_pair
#print axioms ChainGeometry.tests_lower

end
end KiwiLean.R398.Arm

