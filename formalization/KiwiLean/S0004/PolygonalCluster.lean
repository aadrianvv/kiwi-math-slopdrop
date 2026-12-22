import KiwiLean.S0004.GreenChains

/-! S0004 §4: cluster limit for the volume of the original concave chains.
The arbitrary strictly ordered interior offsets are z(0),...,z(n).
The scalar constant is expressed via the positive unit-drop-simplex volume
rather than the optional value 1/(n+1)!. -/
namespace KiwiLean.S0004

open MeasureTheory Filter Set
open scoped BigOperators Topology

/-- Fixed physical endpoints and n+1 interior abscissae coalescing at s.
The extension past the right endpoint is irrelevant to the chain. -/
noncomputable def clusterSites (n : ℕ) (a s b e : ℝ) (z : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r=0 then a else if r≤n+1 then s+e*z (r-1) else b + (r : ℝ) - ((n+2 : ℕ) : ℝ)

lemma clusterSites_left (n : ℕ) (a s b e : ℝ) (z : ℕ → ℝ) :
    clusterSites n a s b e z 0 = a := by simp [clusterSites]

lemma clusterSites_right (n : ℕ) (a s b e : ℝ) (z : ℕ → ℝ) :
    clusterSites n a s b e z (n+2) = b := by simp [clusterSites]

lemma clusterSites_mid (n : ℕ) (a s b e : ℝ) (z : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    clusterSites n a s b e z (j+1) = s+e*z j := by simp [clusterSites,hj]

lemma clusterSites_mono (n : ℕ) (a s b e : ℝ) (z : ℕ → ℝ) (hz : StrictMono z)
    (he : 0 < e) (hL : a < s+e*z 0) (hR : s+e*z n < b) :
    StrictMono (clusterSites n a s b e z) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases i with _|i
  · rw [clusterSites_left,clusterSites_mid n a s b e z (Nat.zero_le n)]
    exact hL
  · rcases lt_trichotomy i n with hi | rfl | hi
    · rw [clusterSites_mid n a s b e z hi.le,clusterSites_mid n a s b e z hi]
      exact add_lt_add_of_le_of_lt (le_refl s) (mul_lt_mul_of_pos_left (hz (Nat.lt_succ_self _)) he)
    · rw [clusterSites_mid _ a s b e z (le_refl _), clusterSites_right]
      exact hR
    · have hnot : ¬ i+1 ≤ n+1 := by omega
      have hnot' : ¬ i+1+1 ≤ n+1 := by omega
      simp only [clusterSites,Nat.succ_ne_zero, hnot,hnot', ite_false]
      push_cast
      linarith

lemma greenHeightSet_restrict_congr (k : ℕ) (a b : ℝ) (x y : ℕ → ℝ)
    (U : Fin k → ℝ) (hxy : ∀ i < k, x i = y i) :
    greenHeightSet k a b x U = greenHeightSet k a b y U := by
  have H : siteGreen k a b x = siteGreen k a b y := by
    ext i j
    simp only [siteGreen,hxy _ i.isLt,hxy _ j.isLt]
  simp only [greenHeightSet,H]

/-- §4's per-chain limit for the actual polygonal polytope; no assumption on
a Jacobian, a determinant asymptotic or the volume convergence is needed. -/
theorem tendsto_scaled_polygonalPoly (n : ℕ) (a s b h : ℝ)
    (has : a < s) (hsb : s < b) (hh : 0 ≤ h)
    (z : ℕ → ℝ) (hz : StrictMono z) (U : ℝ → Fin (n+1) → ℝ)
    (hu : ∀ i, Tendsto (fun e => U e i) (𝓝[>] (0:ℝ)) (𝓝 h))
    (hu0 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ U e i) :
    let γ := (s-a)*(b-s)/(b-a)
    Tendsto (fun e => volume.real (PolygonalPoly (clusterSites n a s b e z) (U e)) / e^n)
      (𝓝[>] (0:ℝ)) (𝓝 ((γ*gapsProd z n) *
        ((h/γ)^(n+1)*volume.real (dropSimplex (ι := Fin (n+1)) 1)))) := by
  refine (tendsto_scaled_greenHeightSet n a s b h has hsb hh z hz U hu hu0).congr' ?_
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx (j : ℕ) : Tendsto (fun e : ℝ => s + e*z j) (𝓝[>] 0) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add (he.mul_const (z j))
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [h1,(hx 0).eventually_const_lt has,(hx n).eventually_lt_const hsb] with e he0 hxa hxb
  have hm := clusterSites_mono n a s b e z hz he0 hxa hxb
  have H := greenHeightSet_eq_polygonalPoly n (clusterSites n a s b e z) hm (U e)
  rw [clusterSites_left,clusterSites_right] at H
  rw [greenHeightSet_restrict_congr (n+1) a b _ (fun j => s+e*z j) (U e)
    (fun j hj => clusterSites_mid n a s b e z (Nat.le_of_lt_succ hj))] at H
  rw [H]

end KiwiLean.S0004
