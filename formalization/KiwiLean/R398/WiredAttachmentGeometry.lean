import KiwiLean.R398.WiredMarginals
import KiwiLean.R404.TriangularContourBoxes

/-! Literal gluing geometry for the lower bound on the conditional arm.
An inner arm, two annular circuits, one fixed-aspect crossing and the
incoming wired path suffice. All crossings and circuits are actual
site events and all four attachments take place at lattice vertices. -/

namespace KiwiLean.R398.Arm

open Set Real
open KiwiLean.R404.Triangular
noncomputable section

def openCircuit (r R : ℕ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds 0 ∧
    ∀ x ∈ C.vertices, r < latticeDist 0 x ∧ latticeDist 0 x ≤ R ∧ x ∈ openSites ω}

def strip (n : ℕ) : Set Site :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ (803*n:ℕ) ∧ 0 ≤ x.2 ∧ x.2 ≤ (n:ℤ)}

def stripCross (n : ℕ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = 0 ∧ y.1 = (803*n:ℕ) ∧ Walk (openSites ω ∩ strip n) x y}

def innerDiskArm (ℓ : ℝ) : Set Config := {ω | EuclideanArm (50*ℓ) ω}

theorem mem_boxAround_zero {x : Site} {n : ℕ} : x ∈ boxAround 0 n ↔ siteRadius x ≤ n := by
  change siteRadius (x-0) ≤ n ↔ _
  rw [sub_zero]

theorem euclideanRadius_le_lattice (x : Site) : euclideanRadius x ≤ 2*(siteRadius x:ℝ) := by
  let a := (x.1:ℝ)
  let b := (x.2:ℝ)
  let m := (siteRadius x:ℝ)
  have hc (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left x.1.natAbs x.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right x.1.natAbs x.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have h₁ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have h₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at h₁ h₂
  have h₃ : a*b ≤ m*m := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hm)
  have hs : euclideanRadius x^2 = a^2+a*b+b^2 := euclideanRadius_sq x
  change euclideanRadius x ≤ 2*m
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius x from norm_nonneg _) (by positivity)).mp
    (by nlinarith [sq_nonneg m])

theorem strip_subset_box (n : ℕ) : strip n ⊆ boxAround 0 (803*n) := by
  intro x hx
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  obtain ⟨hl,hu,hl',hu'⟩ := hx
  change (-((803*n:ℕ):ℤ) ≤ x.1 ∧ x.1 ≤ (803*n:ℕ)) ∧
    (-((803*n:ℕ):ℤ) ≤ x.2 ∧ x.2 ≤ (803*n:ℕ))
  push_cast at *
  exact ⟨⟨by omega,hu⟩,⟨by omega,by omega⟩⟩

private theorem strip_start_inside {n : ℕ} {x : Site} (hx : x ∈ strip n) (x₀ : x.1 = 0)
    {r : ℕ} (hr : n ≤ r) : x ∈ boxAround 0 r := by
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  obtain ⟨_,_,hl,hu⟩ := hx
  change (-((r:ℕ):ℤ) ≤ x.1 ∧ x.1 ≤ (r:ℤ)) ∧
    (-((r:ℕ):ℤ) ≤ x.2 ∧ x.2 ≤ (r:ℤ))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem strip_end_outside {n : ℕ} {y : Site}
    (hy : y.1 = (803*n:ℕ)) {r : ℕ} (hr : r < 803*n) : y ∉ boxAround 0 r := by
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  intro hm
  have hu : y.1 ≤ (r:ℤ) := hm.1.2
  omega

/-- A walk leaving the inside of a lattice circuit visits a circuit site,
and the entire prefix up to that visit stays in the original allowed set. -/
theorem walk_hits_circuit {C : LatticeCycle} {V : Set Site} {x y : Site}
    (h : Walk V x y) (hx : x ∈ C.inside 0) (hy : y ∉ C.inside 0) :
    ∃ z ∈ C.vertices, Walk V x z := by
  have hstep (w : Site) (h : Walk V x w) :
      (∃ z ∈ C.vertices, Walk V x z) ∨ w ∈ C.inside 0 := by
    obtain ⟨hxV,hw⟩ := h
    induction hw with
    | refl => exact Or.inr hx
    | @tail a b hprev he ih =>
      rcases ih with hf | ha
      · exact Or.inl hf
      · by_cases hb : b ∈ C.inside 0
        · exact Or.inr hb
        · exact Or.inl ⟨b,C.adjacent_leave_inside ha he.1 hb,⟨hxV,hprev.tail he⟩⟩
  exact (hstep y h).resolve_right hy

/-- Exact site-event inclusion for the attachment at an arbitrary real
scale ℓ. The larger numerical radii are fixed constants, not asymptotic
assumptions on the outcome of the percolation experiment. -/
theorem attachment_subset {U : Set Site} {ℓ : ℝ} (lp : 1 ≤ ℓ)
    (hu : disk (1604*ℓ) ⊆ U) :
    let n := ⌊ℓ⌋₊
    reach U (100*ℓ) ∩ (innerDiskArm ℓ ∩ (openCircuit (9*n) (20*n) ∩
      (openCircuit (400*n) (802*n) ∩ stripCross n))) ⊆ {ω | BoundaryArm U ω} := by
  dsimp only
  let n := ⌊ℓ⌋₊
  have hn : 1 ≤ n := by
    apply Nat.le_floor
    simpa using lp
  have hnL : (n:ℝ) ≤ ℓ := Nat.floor_le (by linarith)
  have hnL' : ℓ ≤ 2*(n:ℝ) := by
    have hh := Nat.lt_floor_add_one ℓ
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  rintro ω ⟨reachW,⟨⟨p,hp,hpr⟩,⟨⟨Ci,Cis,hib⟩,⟨⟨Co,Cos,hob⟩,⟨x,y,hx,hy,hxy⟩⟩⟩⟩⟩
  obtain ⟨iIn,iOut⟩ := Ci.annular_inside_sandwich Cis (fun z hz => (hib z hz).1)
    (fun z hz => (hib z hz).2.1)
  obtain ⟨oIn,oOut⟩ := Co.annular_inside_sandwich Cos (fun z hz => (hob z hz).1)
    (fun z hz => (hob z hz).2.1)
  have hCi : Ci.vertices ⊆ openSites ω := fun z hz => (hib z hz).2.2
  have hCo : Co.vertices ⊆ openSites ω := fun z hz => (hob z hz).2.2
  have hCoU : Co.inside 0 ⊆ U := by
    intro z hz
    apply hu
    have h := mem_boxAround_zero.mp (oOut hz)
    change euclideanRadius z ≤ 1604*ℓ
    refine (euclideanRadius_le_lattice z).trans ?_
    have h' : (siteRadius z:ℝ) ≤ 802*(n:ℝ) := by exact_mod_cast h
    linarith
  have hpo : p ∉ Ci.inside 0 := by
    intro h
    have hh := mem_boxAround_zero.mp (iOut h)
    have hh' : (siteRadius p:ℝ) ≤ 20*(n:ℝ) := by exact_mod_cast hh
    linarith [euclideanRadius_le_lattice p]
  obtain ⟨i,hi,wi⟩ := walk_hits_circuit (mem_originCluster_iff_walk.mp hp)
    (Ci.center_mem_inside Cis.1) hpo
  have hxo : x ∈ Co.inside 0 := oIn (strip_start_inside hxy.1.2 hx (by omega))
  have hxi : x ∈ Ci.inside 0 := iIn (strip_start_inside hxy.1.2 hx (by omega))
  have hyo : y ∉ Co.inside 0 := fun h => strip_end_outside hy (show 802*n < 803*n by omega) (oOut h)
  have hyi : y ∉ Ci.inside 0 := fun h => strip_end_outside hy (show 20*n < 803*n by omega) (iOut h)
  obtain ⟨ix,hix,wix⟩ := walk_hits_circuit hxy hxi hyi
  obtain ⟨ox,hox,wox⟩ := walk_hits_circuit hxy hxo hyo
  have wio : Walk (openSites ω) i ox :=
    ((Ci.walk_vertices hi hix).mono hCi).trans
      (((walk_reverse wix).trans wox).mono inter_subset_left)
  obtain ⟨a,aw,ar⟩ := reachW
  have aIn : a ∈ Co.inside 0 := oIn (mem_boxAround_zero.mpr (by
    have hh := latticeRadius_le_twice_euclidean a
    have h : (siteRadius a:ℝ) ≤ 400*(n:ℝ) := by linarith
    exact_mod_cast h))
  obtain ⟨b,bu,bw⟩ := aw
  have aw' : a ∈ wired U ω := ⟨b,bu,bw⟩
  obtain ⟨o,ho,w⟩ := walk_hits_circuit (walk_reverse bw) aIn (fun hy' => bu (hCoU hy'))
  have ow := wired_append aw' w
  have woxW := wired_append ow ((Co.walk_vertices ho hox).mono
    (fun z hz => Or.inl (hCo hz) : Co.vertices ⊆ openSites ω ∪ Uᶜ))
  have wiW := wired_append woxW ((walk_reverse wio).mono subset_union_left)
  exact (boundary_iff_wired (hu (by change euclideanRadius 0 ≤ _; rw [euclideanRadius_zero]; linarith))).mpr
    (wired_append wiW ((walk_reverse wi).mono subset_union_left))

end
end KiwiLean.R398.Arm
