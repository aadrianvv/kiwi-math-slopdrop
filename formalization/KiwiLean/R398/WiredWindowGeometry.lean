import KiwiLean.R398.MacroscopicDisk
import KiwiLean.R398.SmoothWindow

/-! A white wired circuit confines the surviving origin core from the
outside; an independent black circuit protects a smaller disk on the
inside. Their fixed scale margins give a positive smoothed window
without any arm exponent input. -/

namespace KiwiLean.R398.Arm

open Set Real Metric
open KiwiLean.R404.Triangular
noncomputable section

def windowScale (ℓ : ℝ) : ℕ := ⌊ℓ/200⌋₊

def extendedStrip (n : ℕ) : Set Site :=
  {x | (25*n:ℕ) ≤ x.1 ∧ x.1 ≤ (160600*n:ℕ) ∧ 0 ≤ x.2 ∧ x.2 ≤ (n:ℤ)}

def extendedCrossing (n : ℕ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = (25*n:ℕ) ∧ y.1 = (160600*n:ℕ) ∧
    Walk (openSites ω ∩ extendedStrip n) x y}

def blackCircuit (r R : ℕ) : Set Config := flipColors ⁻¹' openCircuit r R

def windowWhite (U : Set Site) (ℓ : ℝ) : Set Config :=
  let n := windowScale ℓ
  reach U (100*ℓ) ∩ (openCircuit (9*(4*n)) (20*(4*n)) ∩
    (openCircuit (400*(200*n)) (802*(200*n)) ∩ extendedCrossing n))

def windowBlack (ℓ : ℝ) : Set Config :=
  blackCircuit (9*windowScale ℓ) (20*windowScale ℓ)

def windowGood (U : Set Site) (ℓ : ℝ) : Set Config := windowWhite U ℓ ∩ windowBlack ℓ

theorem windowScale_bounds {ℓ : ℝ} (hℓ : 200 ≤ ℓ) :
    1 ≤ windowScale ℓ ∧ (windowScale ℓ:ℝ) ≤ ℓ/200 ∧ ℓ ≤ 400*(windowScale ℓ:ℝ) := by
  have hn : 1 ≤ windowScale ℓ := by
    unfold windowScale
    apply Nat.le_floor
    norm_num
    linarith
  have hn' : 1 ≤ (windowScale ℓ:ℝ) := by exact_mod_cast hn
  have hmax : ℓ/200 < (windowScale ℓ:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨hn,Nat.floor_le (by positivity),by linarith⟩

private theorem extendedStrip_start_inside {n r : ℕ} {x : Site} (hx : x ∈ extendedStrip n)
    (hx₀ : x.1 = (25*n:ℕ)) (hr : 25*n ≤ r) : x ∈ boxAround 0 r := by
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  obtain ⟨hl,hu,hl',hu'⟩ := hx
  push_cast at *
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem extendedStrip_end_outside {n r : ℕ} {y : Site}
    (hy : y.1 = (160600*n:ℕ)) (hr : r < 160600*n) : y ∉ boxAround 0 r := by
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  intro hh
  have hu := hh.1.2
  omega

theorem extendedStrip_finite (n : ℕ) : (extendedStrip n).Finite := by
  apply (finite_boxAround 0 (160600*n)).subset
  intro x hx
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  obtain ⟨hl,hu,hl',hu'⟩ := hx
  push_cast at *
  exact ⟨⟨by omega,hu⟩,⟨by omega,by omega⟩⟩

private theorem box_subset_disk {n : ℕ} {R : ℝ} (hR : 2*(n:ℝ) ≤ R) :
    boxAround 0 n ⊆ disk R := by
  intro x hx
  have hh : (siteRadius x:ℝ) ≤ n := by exact_mod_cast mem_boxAround_zero.mp hx
  exact (euclideanRadius_le_lattice x).trans (by linarith)

private theorem disk_subset_box {n : ℕ} {r : ℝ} (hr : 2*r ≤ (n:ℝ)) :
    disk r ⊆ boxAround 0 n := by
  intro x hx
  have hx' : euclideanRadius x ≤ r := hx
  have h := latticeRadius_le_twice_euclidean x
  exact mem_boxAround_zero.mpr (by exact_mod_cast (show (siteRadius x:ℝ) ≤ n by linarith))

private theorem white_window_core_upper {U : Set Site} {ℓ : ℝ} (hℓ : 200 ≤ ℓ)
    (hu : disk (1604*ℓ) ⊆ U) {ω : Config} (hw : ω ∈ windowWhite U ℓ) :
    core U ω ⊆ disk (160*(windowScale ℓ:ℝ)) := by
  let n := windowScale ℓ
  have ⟨hn,hnℓ,hℓn⟩ := windowScale_bounds hℓ
  obtain ⟨hreach,⟨⟨Ci,Cis,hib⟩,⟨⟨Co,Cos,hob⟩,⟨x,y,hx,hy,hxy⟩⟩⟩⟩ := hw
  obtain ⟨iIn,iOut⟩ := Ci.annular_inside_sandwich Cis (fun z hz => (hib z hz).1)
    (fun z hz => (hib z hz).2.1)
  obtain ⟨oIn,oOut⟩ := Co.annular_inside_sandwich Cos (fun z hz => (hob z hz).1)
    (fun z hz => (hob z hz).2.1)
  have hCi : Ci.vertices ⊆ openSites ω := fun z hz => (hib z hz).2.2
  have hCo : Co.vertices ⊆ openSites ω := fun z hz => (hob z hz).2.2
  have hCoU : Co.inside 0 ⊆ U := oOut.trans ((box_subset_disk (by push_cast; linarith)).trans hu)
  have hCiU : Ci.inside 0 ⊆ U := iOut.trans ((box_subset_disk (by push_cast; linarith)).trans hu)
  have hxi : x ∈ Ci.inside 0 := iIn (extendedStrip_start_inside hxy.1.2 hx (by omega))
  have hxo : x ∈ Co.inside 0 := oIn (extendedStrip_start_inside hxy.1.2 hx (by omega))
  have hyi : y ∉ Ci.inside 0 := fun h =>
    extendedStrip_end_outside hy (show 20*(4*n) < 160600*n by omega) (iOut h)
  have hyo : y ∉ Co.inside 0 := fun h =>
    extendedStrip_end_outside hy (show 802*(200*n) < 160600*n by omega) (oOut h)
  obtain ⟨ix,hix,wix⟩ := walk_hits_circuit hxy hxi hyi
  obtain ⟨ox,hox,wox⟩ := walk_hits_circuit hxy hxo hyo
  obtain ⟨a,aw,ar⟩ := hreach
  have aIn : a ∈ Co.inside 0 := oIn (disk_subset_box (by push_cast; linarith) ar)
  obtain ⟨b,bu,bw⟩ := aw
  have aw' : a ∈ wired U ω := ⟨b,bu,bw⟩
  obtain ⟨o,ho,w⟩ := walk_hits_circuit (walk_reverse bw) aIn (fun hy' => bu (hCoU hy'))
  have ow := wired_append aw' w
  have woxW := wired_append ow ((Co.walk_vertices ho hox).mono
    (fun z hz => Or.inl (hCo hz) : Co.vertices ⊆ openSites ω ∪ Uᶜ))
  have wio : Walk (openSites ω) ox ix := ((walk_reverse wox).trans wix).mono inter_subset_left
  have ixW := wired_append woxW (wio.mono subset_union_left)
  have hC : WiredCircuit Ci U ω := ⟨Cis,hCiU,hCi,ix,hix,ixW⟩
  exact hC.shield.core_inside.trans (iOut.trans (box_subset_disk (by push_cast; ring_nf; rfl)))

private theorem black_window_far {U : Set Site} {ℓ : ℝ} (hℓ : 200 ≤ ℓ)
    (hu : disk (1604*ℓ) ⊆ U) {ω : Config} (hB : ω ∈ windowBlack ℓ) :
    ω ∉ reach U (4*(windowScale ℓ:ℝ)) := by
  let n := windowScale ℓ
  have ⟨_,hnℓ,_⟩ := windowScale_bounds hℓ
  obtain ⟨C,hC,hb⟩ := hB
  obtain ⟨iIn,iOut⟩ := C.annular_inside_sandwich hC (fun z hz => (hb z hz).1)
    (fun z hz => (hb z hz).2.1)
  have hBsub : boxAround 0 (20*n) ⊆ U := (box_subset_disk (by push_cast; linarith)).trans hu
  rintro ⟨a,⟨b,hbU,hbw⟩,ar⟩
  have haI : a ∈ C.inside 0 := iIn (disk_subset_box (by push_cast; linarith) ar)
  have hbI : b ∉ C.inside 0 := fun h => hbU (hBsub (iOut h))
  obtain ⟨z,hz,hwalk⟩ := walk_hits_circuit (walk_reverse hbw) haI hbI
  have hzU : z ∈ U := hBsub (hb z hz).2.1
  have hzOpen := (hwalk.target_mem).resolve_right (fun h => h hzU)
  have hzClosed := (hb z hz).2.2
  change flipColors ω z = true at hzClosed
  change ω z = true at hzOpen
  simp [flipColors,hzOpen] at hzClosed

theorem windowGood_radius {U : Set Site} (dom : Domain U) {ℓ : ℝ} (hℓ : 200 ≤ ℓ)
    (hu : disk (1604*ℓ) ⊆ U) {ω : Config} (h : ω ∈ windowGood U ℓ) :
    ℓ/200 ≤ radius (core U ω) ∧ radius (core U ω) ≤ (9/10)*ℓ := by
  let n := windowScale ℓ
  have ⟨hn,hnℓ,hℓn⟩ := windowScale_bounds hℓ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have far := black_window_far hℓ hu h.2
  have lower := retained_radius (show (2:ℝ) < 4*n by linarith) dom.1 far
  have upper := white_window_core_upper hℓ hu h.1
  have h0 : 0 ∈ core U ω :=
    retained (show (1:ℝ) ≤ 4*n by linarith) far (disk_zero (by linarith))
  have inner : ball (0:ℂ) (1/2) ⊆ tileRegion (core U ω) := by
    have hc : center 0 = 0 := by rw [← norm_eq_zero,center_norm,euclideanRadius_zero]
    simpa only [hc] using interior_ball_half h0
  have outer := (tileRegion_mono upper).trans (disk_outer (160*n))
  have up := (crad_bounds (by norm_num : (0:ℝ) < 1/2) inner outer).2
  change radius (core U ω) ≤ 160*(n:ℝ)+1 at up
  exact ⟨by linarith,by linarith⟩

theorem windowGood_lower {U : Set Site} (dom : Domain U) {ℓ : ℝ} (hℓ : 200 ≤ ℓ)
    (hu : disk (1604*ℓ) ⊆ U) {ω : Config} (h : ω ∈ windowGood U ℓ) :
    (1/200:ℝ)^2*(1/10:ℝ)^6 ≤ sample Transform.window ℓ U ω := by
  let r := radius (core U ω)
  have hp : 0 < ℓ := by linarith
  obtain ⟨hlo,hhi⟩ := windowGood_radius dom hℓ hu h
  have hr : 0 < r := (by positivity : 0 < ℓ/200).trans_le hlo
  have ratioLo : (1:ℝ)/200 ≤ r/ℓ := (le_div_iff₀ hp).2 (by linarith)
  have ratioHi : r/ℓ ≤ (9:ℝ)/10 := (div_le_iff₀ hp).2 hhi
  have he : Real.exp (-log (ℓ/r)) = r/ℓ := by
    rw [Real.exp_neg,Real.exp_log (div_pos hp hr),inv_div]
  have he₂ : Real.exp (-2*log (ℓ/r)) = (r/ℓ)^2 := by
    rw [show -2*log (ℓ/r) = -(log (ℓ/r)) + -(log (ℓ/r)) by ring,Real.exp_add,he,pow_two]
  rw [sample,ite_eq_left hr,Transform.window,he₂,he,max_eq_left (by linarith)]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) ratioLo 2)
    (pow_le_pow_left₀ (by norm_num) (by linarith : 1/10 ≤ 1-r/ℓ) 6)
    (by norm_num) (by positivity)

end
end KiwiLean.R398.Arm
