import KiwiLean.R404.TriangularShortcutPower
import KiwiLean.R404.TriangularEuclideanArmConditioning

/-! R404 SHORTCUTS §2: the literal equilateral near-revisit,
large-intervening-diameter criterion sits inside the discrete
grid shortcut-error event. Explicit radius comparisons separate
the mesh rounding from the macroscopic probability estimate. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s ≤ 2*(siteRadius s:ℝ) := by
  let a := (s.1 : ℝ)
  let b := (s.2 : ℝ)
  let m := (siteRadius s : ℝ)
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have ha₂ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have hb₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at ha₂ hb₂
  have hab : a*b ≤ m*m := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hm)
  have he : euclideanRadius s ^ 2 = a^2+a*b+b^2 := euclideanRadius_sq s
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) (by positivity)).mp
    (by nlinarith only [ha₂,hb₂,hab,he,sq_nonneg m])

theorem scaledEquilateral_latticeDist_comparison {R : ℝ} (hR : 0 < R) (x y : Site) :
    (latticeDist x y : ℝ) ≤ 2*(R*dist (scaledEquilateral R x) (scaledEquilateral R y)) ∧
      R*dist (scaledEquilateral R x) (scaledEquilateral R y) ≤ 2*(latticeDist x y : ℝ) := by
  rw [dist_comm,dist_scaledEquilateral_eq hR,← mul_div_assoc,mul_comm R, mul_div_cancel_right₀ _ hR.ne']
  exact ⟨latticeRadius_le_twice_euclidean (y-x),euclideanRadius_le_two_siteRadius (y-x)⟩

private theorem scaledEquilateral_zero (R : ℝ) : scaledEquilateral R 0 = 0 := by
  have h0 : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
  rw [scaledEquilateral,h0,smul_zero]

def euclideanBadShortcutEvent (R W δ γ d η : ℝ) : Set Config :=
  {ω | ∃ (a b : Site) (p : latticeWalkGraph.Walk a b) (k l m₁ m₂ : ℕ),
    p.IsPath ∧ (∀ z ∈ p.support, z ∈ openSites ω) ∧
    0 < k ∧ k < l ∧ l < p.length ∧
    k ≤ m₁ ∧ m₁ ≤ l ∧ k ≤ m₂ ∧ m₂ ≤ l ∧
    ‖scaledEquilateral R (p.getVert k)‖ ≤ W ∧
    dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert l)) ≤ δ ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert 0)) ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert p.length)) ∧
    d < dist (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R (p.getVert m₂)) ∧
    ¬Walk (openSites ω ∩ locatedDisk R (scaledEquilateral R (p.getVert k)) η) (p.getVert k) (p.getVert l)}

theorem euclideanBadShortcut_subset_discrete {R W δ γ d η : ℝ} {B s t T : ℕ}
    (hR : 0 < R) (hW : 2*(R*W) ≤ (B : ℝ)) (hδ : 2*(R*δ) ≤ (s : ℝ))
    (hγ : 2*((t+s : ℕ) : ℝ) < R*γ) (hd : 4*((t+s : ℕ) : ℝ) < R*d)
    (hδd : δ ≤ d/2) (hη : 2*((T+s : ℕ) : ℝ) ≤ R*η) :
    euclideanBadShortcutEvent R W δ γ d η ⊆ badShortcutEvent B s t T := by
  rintro ω ⟨a,b,p,k,l,m₁,m₂,hPath,hOpen,hk,hkl,hl,hkm₁,hm₁l,hkm₂,hm₂l,hNorm,hNear,hA,hB,hDia,hNo⟩
  let x := p.getVert k
  let y := p.getVert l
  let dxy (u v : Site) := dist (scaledEquilateral R u) (scaledEquilateral R v)
  have hD₁ : ∃ m, k ≤ m ∧ m ≤ l ∧ d/2 < dxy x (p.getVert m) := by
    by_cases h : d/2 < dxy x (p.getVert m₁)
    · exact ⟨m₁,hkm₁,hm₁l,h⟩
    · refine ⟨m₂,hkm₂,hm₂l,?_⟩
      have H := dist_triangle (scaledEquilateral R (p.getVert m₁))
        (scaledEquilateral R x) (scaledEquilateral R (p.getVert m₂))
      rw [dist_comm (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R x)] at H
      exact (show d/2 < dxy x (p.getVert m₂) by linarith only [hDia,H,le_of_not_gt h])
  obtain ⟨m,hkm,hml,hM⟩ := hD₁
  have hDpos : 0 < d := by
    have H : 0 ≤ (4 : ℝ)*((t+s : ℕ) : ℝ) := by positivity
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hR.le h)) (H.trans_lt hd)
  have hkm' : k < m := by
    by_contra hn
    have H : m = k := by omega
    rw [H] at hM
    simp only [dxy,x,dist_self] at hM
    linarith only [hDpos,hM]
  have hml' : m < l := by
    by_contra hn
    have H : m = l := by omega
    rw [H] at hM
    linarith only [hM,hNear,hδd]
  have hCenter : x ∈ boxAround 0 B := by
    change latticeDist 0 x ≤ B
    have H := (scaledEquilateral_latticeDist_comparison hR 0 x).1
    rw [scaledEquilateral_zero,dist_zero_left] at H
    exact_mod_cast H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hR.le) (by norm_num)).trans hW)
  have hNear' : y ∈ boxAround x s := by
    change latticeDist x y ≤ s
    exact_mod_cast ((scaledEquilateral_latticeDist_comparison hR x y).1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNear hR.le) (by norm_num))).trans hδ
  have hDistFar {z : Site} (H : 2*((t+s : ℕ) : ℝ) < R*dxy x z) :
      z ∉ boxAround x (t+s) := by
    intro hz
    have H₀ : (latticeDist x z : ℝ) ≤ ((t+s : ℕ) : ℝ) := by exact_mod_cast (show latticeDist x z ≤ t+s from hz)
    have H₁ := (scaledEquilateral_latticeDist_comparison hR x z).2
    linarith only [H,H₀,H₁]
  have hNo' : ¬Walk (openSites ω ∩ boxAround x (T+s)) x y := by
    intro H
    apply hNo
    refine H.mono (inter_subset_inter Subset.rfl ?_)
    intro z hz
    change dist (scaledEquilateral R z) (scaledEquilateral R x) ≤ η
    rw [dist_comm]
    have H₀ : (latticeDist x z : ℝ) ≤ ((T+s : ℕ) : ℝ) := by exact_mod_cast (show latticeDist x z ≤ T+s from hz)
    have H₁ := (scaledEquilateral_latticeDist_comparison hR x z).2
    have hh : R*dist (scaledEquilateral R x) (scaledEquilateral R z) ≤ R*η := by
      linarith only [H₀,H₁,hη]
    exact le_of_mul_le_mul_left hh hR
  exact ⟨a,b,p,k,m,l,hPath,hOpen,hk,hkm',hml',hl,hCenter,hNear',
    hDistFar (hγ.trans_le (mul_le_mul_of_nonneg_left hA hR.le)),
    hDistFar (hγ.trans_le (mul_le_mul_of_nonneg_left hB hR.le)),
    hDistFar (by
      have hh := mul_lt_mul_of_pos_left hM hR
      linarith only [hh,hd]),hNo'⟩

theorem measureReal_euclideanBadShortcut_power {R W δ γ d η : ℝ} {B s t T : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (hR : 0 < R)
    (hW : 2*(R*W) ≤ (B : ℝ)) (hδ : 2*(R*δ) ≤ (s : ℝ))
    (hγ : 2*((t+s : ℕ) : ℝ) < R*γ) (hd : 4*((t+s : ℕ) : ℝ) < R*d)
    (hδd : δ ≤ d/2) (hη : 2*((T+s : ℕ) : ℝ) ≤ R*η)
    (hs : 0 < s) (hsB : s ≤ B) (hst : 2*s+1 < t) (htT : t+1 ≤ T)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hSix : ∀ i : boxAround 0 (B/s+1),
      (siteLaw p).real {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t} ≤
        C * (((2*s+1 : ℕ) : ℝ)/(t : ℝ))^(2+β)) :
    (siteLaw p).real (euclideanBadShortcutEvent R W δ γ d η) ≤
      25*C*(3 : ℝ)^(2+β)*((B : ℝ)/(t : ℝ))^2*((s : ℝ)/(t : ℝ))^β :=
  (measureReal_mono (euclideanBadShortcut_subset_discrete hR hW hδ hγ hd hδd hη)).trans
    (measureReal_badShortcut_power p hs hsB hst htT hC hβ hSix)

#print axioms euclideanBadShortcut_subset_discrete
#print axioms measureReal_euclideanBadShortcut_power

end KiwiLean.R404.Triangular
