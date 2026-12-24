import KiwiLean.R411.KarlinReduction

/-! # Reduction for caps below the Chebyshev cap

At any cap, the polynomial of degree n−1 contributes an endpoint witness.
A stationary comparison at the Chebyshev cap that lies below that witness
therefore controls every smaller cap.
-/
namespace KiwiLean.R411
open Set Polynomial Polynomial.Chebyshev
open Spline (D sigma chebyshev_endpoint eval_iterated_deriv)

variable {n k : ℕ} {a b τ σ x : ℝ} {F : ℝ → ℝ}

theorem JetClass.mono (hf : JetClass n τ a b F) (h : τ ≤ σ) : JetClass n σ a b F :=
  ⟨hf.1,hf.2.1,fun x hx y hy => (hf.2.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem JetClass.flip (hf : JetClass n τ a b F) (hn : 0 < n) :
    JetClass n τ a b (rescale (a+b) (-1) F) := by
  have hm (t : ℝ) (ht : t ∈ Icc a b) : a+b+(-1)*t ∈ Icc a b :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h := hf.transform hn hm
  rwa [abs_neg,abs_one,one_pow,one_mul] at h

theorem polynomial_cap (hn : 2 ≤ n) (hτ : 0 ≤ τ) :
    JetClass n τ (-1) 1 (fun t => (T ℝ (n-1:ℕ)).eval t) := by
  refine ⟨Alternation.smooth_eval _ _,?_,?_⟩
  · intro t ht
    dsimp only
    conv => lhs; rw [←Real.cos_arccos ht.1 ht.2,T_real_cos]
    exact Real.abs_cos_le_one _
  intro t _ s _
  rw [eval_iterated_deriv]
  dsimp only
  rw [Alternation.top (by omega : 0 < n-1),Alternation.top (by omega : 0 < n-1),
    sub_self,abs_zero]
  exact mul_nonneg hτ (abs_nonneg _)

theorem prev_ratio (hn : 2 ≤ n) (hk : k < n) :
    D (n-1) k / D n k = ((n:ℝ)-1)*(n-k)/(n*(n-1+k)) := by
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
  have hs : (0:ℝ) < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have he : ((n+k).factorial : ℝ) = ((n:ℝ)+k)*(n-1+k).factorial := by
    conv => lhs; rw [show n+k = (n-1+k)+1 by omega,Nat.factorial_succ]
    rw [Nat.cast_mul,show n-1+k+1 = n+k by omega,Nat.cast_add]
  have he' : ((n-k).factorial : ℝ) = ((n:ℝ)-k)*(n-1-k).factorial := by
    conv => lhs; rw [show n-k = (n-1-k)+1 by omega,Nat.factorial_succ]
    rw [Nat.cast_mul,show n-1-k+1 = n-k by omega,Nat.cast_sub hk.le]
  unfold D
  rw [he,he',Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  field_simp

theorem cap_endpoint_bound (hk : k < n) (hτ : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F) : |iteratedDeriv k F 1| ≤ D n k := by
  have hn : 0 < n := by omega
  have h := nodal_comparison hk _ (hf.mono hτ) 1 ⟨by norm_num,le_rfl⟩ (Or.inl rfl)
  rwa [Spline.D_eval (by omega : 0 < n) hk.le,abs_of_pos (by unfold D; positivity : 0 < D n k)] at h

#print axioms prev_ratio

theorem JetClass.move (hf : JetClass n τ a b F) (hn : 0 < n)
    {c s l u : ℝ} (hs : |s| = 1) (hm : ∀ t ∈ Icc l u, c+s*t ∈ Icc a b) :
    JetClass n τ l u (rescale c s F) := by
  have hh := hf.transform hn hm
  rwa [hs,one_pow,one_mul] at hh

theorem moved_abs (hf : JetClass n τ a b F) (hk : k < n)
    {c s : ℝ} (hs : |s| = 1) (x : ℝ) :
    |iteratedDeriv k (rescale c s F) x| = |iteratedDeriv k F (c+s*x)| := by
  rw [rescale_jet hf.1 hk,abs_mul,abs_pow,hs,one_pow,one_mul]

theorem JetClass.left_peak_of_cap (hk : k < n) (hf : JetClass n τ (-1) 1 F) :
    ∃ (G : ℝ → ℝ) (d : ℝ), JetClass n τ 0 2 G ∧ d ∈ Icc 0 1 ∧
    IsMaxOn (fun t => |iteratedDeriv k G t|) (Icc 0 2) d ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv k F x| ≤ |iteratedDeriv k G d| := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp hf.1).1 k (by omega)
  obtain ⟨x,hx,hp⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (by norm_num : (-1:ℝ) ≤ 1)) hc.abs.continuousOn
  have hn : 0 < n := by omega
  suffices ∃ (s d : ℝ), |s| = 1 ∧ d ∈ Icc 0 1 ∧ -s+s*d = x ∧
      ∀ t ∈ Icc (0:ℝ) 2, -s+s*t ∈ Icc (-1:ℝ) 1 by
    obtain ⟨s,d,hs,hd,he,hm⟩ := this
    refine ⟨_,d,hf.move hn hs hm,hd,?_,?_⟩
    · intro t ht
      change |iteratedDeriv k (rescale (-s) s F) t| ≤ |iteratedDeriv k (rescale (-s) s F) d|
      rw [moved_abs hf hk hs,moved_abs hf hk hs,he]
      exact hp (hm t ht)
    intro t ht
    rw [moved_abs hf hk hs,he]
    exact hp ht
  rcases le_total x 0 with h|h
  · exact ⟨1,1+x,abs_one,⟨by linarith [hx.1],by linarith⟩,by ring,
      fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  exact ⟨-1,1-x,by norm_num,⟨by linarith [hx.2],by linarith⟩,by ring,
    fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩

def StationaryCap (n k : ℕ) (τ : ℝ) :=
  ∀ (F : ℝ → ℝ) (d : ℝ), JetClass n τ 0 2 F → d ∈ Ioc (0:ℝ) 1 →
    iteratedDeriv (k+1) F d = 0 →
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧ |iteratedDeriv k F d| ≤ |iteratedDeriv k G 1|

theorem cap_transfer (hk : k+1 < n) (hu : τ ≤ sigma n)
    (hs : StationaryCap n k τ) (hf : JetClass n τ (-1) 1 F) {e : ℝ} (he : |e| = 1) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv k F x| ≤ |iteratedDeriv k G e| := by
  have hkn : k < n := by omega
  have hn : 0 < n := by omega
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := JetClass.left_peak_of_cap hkn hf
  suffices ∃ H, JetClass n τ (-1) 1 H ∧ |iteratedDeriv k G d| ≤ |iteratedDeriv k H 1| by
    obtain ⟨H,hh,h⟩ := this
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 0+e*t ∈ Icc (-1:ℝ) 1 := by
      rw [zero_add,mem_Icc,←abs_le,abs_mul,he,one_mul]
      exact abs_le.mpr ht
    refine ⟨_,hh.move hn he hm,fun x hx => (hbound x hx).trans ?_⟩
    rwa [moved_abs hh hkn he,zero_add,←sq,←sq_abs,he,one_pow]
  rcases hd.1.eq_or_lt with h|h
  · have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) 2 :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have ha : |(-1:ℝ)| = 1 := by norm_num
    refine ⟨_,hg.move hn ha hm,?_⟩
    rw [moved_abs hg hkn ha,←h,show (1:ℝ)+-1*1=0 by norm_num]
  exact hs G d hg ⟨h,hd.2⟩ (peak_stationary hk (hg.mono hu) ⟨h,by linarith [hd.2]⟩ hp)

#print axioms cap_transfer

theorem karlin_of_cap (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hs : StationaryCap n k τ) : Karlin n k τ := by
  have bounded (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : BddAbove (jetValues n k τ t) := by
    refine ⟨D n k,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h⟩ := cap_transfer hk hu hs hF abs_one
    exact (h t ht).trans (cap_endpoint_bound (by omega) hu hG)
  have sup_le (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (e : ℝ) (he : |e| = 1) :
      pointSup n k τ x ≤ pointSup n k τ e := by
    apply csSup_le (jetValues_nonempty hl _ _ _)
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h⟩ := cap_transfer hk hu hs hF he
    exact (h x hx).trans (le_csSup (bounded e (abs_le.mp he.le)) ⟨G,hG,rfl⟩)
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  refine ⟨⟨⟨1,hp,rfl⟩,?_⟩,le_antisymm (sup_le _ hp _ (by norm_num)) (sup_le _ hm _ abs_one)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact sup_le t ht _ abs_one

theorem karlin_of_prev (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hs : ∀ (F : ℝ → ℝ) (d : ℝ), JetClass n τ 0 2 F → d ∈ Ioc (0:ℝ) 1 →
      iteratedDeriv (k+1) F d = 0 → |iteratedDeriv k F d| ≤ D (n-1) k) : Karlin n k τ := by
  apply karlin_of_cap hk hl hu
  intro F d hF hd hz
  refine ⟨_,polynomial_cap (by omega) hl,?_⟩
  rw [chebyshev_endpoint (by omega : 0 < n-1) (by omega : k ≤ n-1)]
  exact (hs F d hF hd hz).trans (le_abs_self _)

#print axioms karlin_of_prev
end KiwiLean.R411
