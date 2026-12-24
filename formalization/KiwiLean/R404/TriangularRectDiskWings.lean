import KiwiLean.R398.KSDiskAngularCrossing

/-! Connect the four sides of a small square to the four cardinal
points of the disk without a homeomorphism. Horizontal extensions
stay in the horizontal band, vertical extensions in the vertical
band, and any meeting point must be on both original paths. -/

noncomputable section

open Set Real Complex Function
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped ENNReal Classical Topology

namespace KiwiLean.R404.Triangular

def diskHalfSquare : Set ℂ := {z | |z.re| ≤ (1/2:ℝ) ∧ |z.im| ≤ (1/2:ℝ)}

private def diskWing (P Q : ℂ →L[ℝ] ℝ) : Set ℂ :=
  {z | (1/2:ℝ) < |P z| ∧ |Q z| ≤ (1/2:ℝ) ∧ ‖z‖ ≤ 1}

private theorem halfSquare_norm_le_one {z : ℂ} (h : z ∈ diskHalfSquare) : ‖z‖ ≤ 1 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [h.1,h.2])

private theorem wing_segment {S : Set ℂ} {p c : ℂ} (P Q : ℂ →L[ℝ] ℝ)
    (hp : p ∈ S) (hpN : ‖p‖ ≤ 1) (hcN : ‖c‖ = 1) {s : ℝ} (hs : |s| = 1)
    (hpP : P p = s/2) (hcP : P c = s) (hpQ : |Q p| ≤ (1/2:ℝ)) (hcQ : Q c = 0) :
    JoinedIn (S ∪ diskWing P Q) c p := by
  let f (t : ℝ) := (1-t) • c + t • p
  have hc : Continuous f := by dsimp [f]; fun_prop
  refine JoinedIn.ofLine hc.continuousOn ?_ ?_ ?_
  · simp [f]
  · simp [f]
  · rintro z ⟨t,ht,rfl⟩
    by_cases h : t = 1
    · exact .inl (by simpa [f,h] using hp)
    · apply Or.inr
      have hT : t < 1 := lt_of_le_of_ne ht.2 h
      have ht₀ := ht.1
      have h₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
      have hR : P (f t) = (1-t/2)*s := by
        simp only [f,map_add,map_smul,hcP,hpP,smul_eq_mul]
        ring
      have hI : Q (f t) = t*Q p := by
        simp only [f,map_add,map_smul,hcQ,smul_eq_mul,mul_zero,zero_add]
      refine ⟨?_,?_,?_⟩
      · rw [hR,abs_mul,abs_of_nonneg (by linarith only [hT] : 0 ≤ 1-t/2),hs,mul_one]
        linarith only [hT]
      · rw [hI,abs_mul,abs_of_nonneg ht₀]
        calc
          _ ≤ (1:ℝ)*|Q p| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ ≤ _ := by rwa [one_mul]
      · calc
          ‖f t‖ ≤ ‖(1-t) • c‖ + ‖t • p‖ := norm_add_le _ _
          _ = (1-t)*1+t*‖p‖ := by
            rw [norm_smul,norm_smul,Real.norm_of_nonneg h₁,Real.norm_of_nonneg ht₀,hcN]
          _ ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hpN ht₀]

private theorem join_horizontal_wings {S : Set ℂ} (hS : S ⊆ diskHalfSquare)
    {x y : ℂ} (hx : x.re = -(1/2:ℝ)) (hy : y.re = (1/2:ℝ)) (p : JoinedIn S x y) :
    JoinedIn (S ∪ diskWing Complex.reCLM Complex.imCLM) 1 (-1) := by
  have hX := hS p.source_mem
  have hY := hS p.target_mem
  have r : JoinedIn (S ∪ diskWing Complex.reCLM Complex.imCLM) 1 y :=
    wing_segment Complex.reCLM Complex.imCLM p.target_mem (halfSquare_norm_le_one hY)
      (by simp) (s := 1) (by norm_num) hy (by simp) hY.2 (by simp)
  have l : JoinedIn (S ∪ diskWing Complex.reCLM Complex.imCLM) (-1) x :=
    wing_segment Complex.reCLM Complex.imCLM p.source_mem (halfSquare_norm_le_one hX)
      (by simp) (s := -1) (by norm_num) (by change x.re = (-1:ℝ)/2; linarith only [hx]) (by simp) hX.2 (by simp)
  exact (r.trans (p.symm.mono Set.subset_union_left)).trans l.symm

private theorem join_vertical_wings {S : Set ℂ} (hS : S ⊆ diskHalfSquare)
    {x y : ℂ} (hx : x.im = -(1/2:ℝ)) (hy : y.im = (1/2:ℝ)) (p : JoinedIn S x y) :
    JoinedIn (S ∪ diskWing Complex.imCLM Complex.reCLM) Complex.I (-Complex.I) := by
  have hX := hS p.source_mem
  have hY := hS p.target_mem
  have r : JoinedIn (S ∪ diskWing Complex.imCLM Complex.reCLM) Complex.I y :=
    wing_segment Complex.imCLM Complex.reCLM p.target_mem (halfSquare_norm_le_one hY)
      (by simp) (s := 1) (by norm_num) hy (by simp) hY.1 (by simp)
  have l : JoinedIn (S ∪ diskWing Complex.imCLM Complex.reCLM) (-Complex.I) x :=
    wing_segment Complex.imCLM Complex.reCLM p.source_mem (halfSquare_norm_le_one hX)
      (by simp) (s := -1) (by norm_num) (by change x.im = (-1:ℝ)/2; linarith only [hx]) (by simp) hX.1 (by simp)
  exact (r.trans (p.symm.mono Set.subset_union_left)).trans l.symm

private theorem extend_path_mem {S : Set ℂ} {a b : ℂ} (p : JoinedIn S a b) (t : ℝ) :
    p.somePath.extend t ∈ S := by
  have hm := Set.mem_range_self (f := p.somePath.extend) t
  rw [Path.extend_range] at hm
  obtain ⟨s,hs⟩ := hm
  rw [← hs]
  exact p.somePath_mem s

/-- Opposite-side paths in the small square cannot lie in disjoint
sets. The disk endpoint crossing theorem from R398 is native and
requires no additional Jordan/Schoenflies premise. -/
theorem squareOppositePaths_not_disjoint {S T : Set ℂ}
    (hS : S ⊆ diskHalfSquare) (hT : T ⊆ diskHalfSquare) (hST : Disjoint S T)
    {u v x y : ℂ} (hu : u.re = -(1/2:ℝ)) (hv : v.re = (1/2:ℝ))
    (hx : x.im = -(1/2:ℝ)) (hy : y.im = (1/2:ℝ))
    (p : JoinedIn S u v) (q : JoinedIn T x y) : False := by
  have P := join_horizontal_wings hS hu hv p
  have Q := join_vertical_wings hT hx hy q
  have d0 : direction 0 = (1:ℂ) := by
    apply Complex.ext <;> simp [SC.dir_re,SC.dir_im]
  have d1 : direction (π/2) = Complex.I := by
    apply Complex.ext <;> simp [SC.dir_re,SC.dir_im]
  have d2 : direction π = (-1:ℂ) := by
    apply Complex.ext <;> simp [SC.dir_re,SC.dir_im]
  have d3 : direction (3*π/2) = -Complex.I := by
    rw [show 3*π/2 = π+π/2 by ring,SC.dir_add,d2,d1]
    simp
  have hPi := Real.pi_pos
  obtain ⟨s,t,heq⟩ := KS.alternate_angles_paths_meet
    P.somePath.continuous_extend Q.somePath.continuous_extend
    (fun s => (extend_path_mem P s).elim (fun h => halfSquare_norm_le_one (hS h)) fun h => h.2.2)
    (fun t => (extend_path_mem Q t).elim (fun h => halfSquare_norm_le_one (hT h)) fun h => h.2.2)
    (show (0:ℝ) < π/2 by linarith only [hPi])
    (show π/2 < π by linarith only [hPi])
    (show π < 3*π/2 by linarith only [hPi])
    (show 3*π/2 < 0+2*π by linarith only [hPi])
    (P.somePath.extend_zero.trans d0.symm) (P.somePath.extend_one.trans d2.symm)
    (Q.somePath.extend_zero.trans d1.symm) (Q.somePath.extend_one.trans d3.symm)
  let z := P.somePath.extend s
  have hPS : z ∈ S ∪ diskWing Complex.reCLM Complex.imCLM := extend_path_mem P s
  have hQT : z ∈ T ∪ diskWing Complex.imCLM Complex.reCLM := by
    change P.somePath.extend s ∈ _
    rw [heq]
    exact extend_path_mem Q t
  have hIm : |z.im| ≤ (1/2:ℝ) := hPS.elim (fun h => (hS h).2) fun h => h.2.1
  have hRe : |z.re| ≤ (1/2:ℝ) := hQT.elim (fun h => (hT h).1) fun h => h.2.1
  exact Set.disjoint_left.mp hST
    (hPS.elim id fun h => (not_lt_of_ge hRe h.1).elim)
    (hQT.elim id fun h => (not_lt_of_ge hIm h.1).elim)

#print axioms squareOppositePaths_not_disjoint

end KiwiLean.R404.Triangular

