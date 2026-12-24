import KiwiLean.P6b.SplitExtrema
import KiwiLean.P6b.BalancedShift
import KiwiLean.P6b.SpreadBounds

/-! Exact simultaneous construction bounds at zero limiting offset.
The cut is placed in the final class, which grows linearly even here. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes KiwiLean.P6b.Split Finset Filter
open scoped Topology
noncomputable section

private theorem make_frame {I : Type} (m : I → ℕ) (k : I) {h : ℕ} (hh : h < m k) :
    ∃ F : Frame (Σ i, Fin (m i)) I, F.c = Sigma.fst ∧ F.S.card = h := by
  let p : Σ i, Fin (m i) := ⟨k,⟨0,by omega⟩⟩
  let f : Fin h ↪ Σ i, Fin (m i) :=
    ⟨fun i ↦ ⟨k,⟨i.val+1,by omega⟩⟩,by
      intro i j he
      have hv := congrArg (fun x : Σ i, Fin (m i) ↦ x.2.val) he
      exact Fin.ext (Nat.add_right_cancel hv)⟩
  let S := univ.map f
  have he (x : Σ i, Fin (m i)) :
      x ∈ S ↔ x.1=k ∧ 0 < x.2.val ∧ x.2.val ≤ h := by
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ⟨rfl,Nat.succ_pos _,i.isLt⟩
    · rintro ⟨hk,hp,hu⟩
      obtain ⟨i,j⟩ := x
      change i=k at hk
      subst i
      change 0 < j.val at hp
      change j.val ≤ h at hu
      let z : Fin h := ⟨j.val-1,by omega⟩
      have hz : (⟨z.val+1,by omega⟩ : Fin (m k)) = j := by
        apply Fin.ext
        dsimp only [z]
        omega
      refine mem_map.mpr ⟨z,mem_univ _,?_⟩
      exact congrArg (fun w : Fin (m k) ↦ (⟨k,w⟩ : Σ i, Fin (m i))) hz
  let F : Frame (Σ i, Fin (m i)) I := {
    c := Sigma.fst
    l := fun x ↦ x.2.val
    p := p
    S := S
    inj := by
      rintro ⟨i,u⟩ ⟨j,v⟩ hij huv
      change i=j at hij
      subst j
      have he : u = v := Fin.ext huv
      rw [he]
    zero := rfl
    same := fun hx ↦ ((he _).mp hx).1
    pos := fun hx ↦ ((he _).mp hx).2.1
    down := fun hy hc hp hl ↦ (he _).mpr ⟨hc,hp,hl.le.trans ((he _).mp hy).2.2⟩ }
  exact ⟨F,rfl,by simp [F,S]⟩

theorem corrected_extrema {I : Type} [Fintype I] [LinearOrder I] {p : ℝ} {n K : ℕ}
    (m : I → ℕ) (k : I) (hn : 0 < n) (hK : K < m k) (hs : ∑ i, m i = n)
    (hc : ((∑ i, (m i)^2 : ℕ):ℝ) ≤ cap p n*(n:ℝ)^2 + 2*K) :
    (∏ i, (m i).factorial) ≤ (K+1)*fPlus n (1-p) ∧
    fMinus n p * (∏ i, (m i).factorial) ≤ (K+1)*n.factorial := by
  obtain ⟨F,hF,hS⟩ := make_frame m k hK
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hcard : Fintype.card (Σ i, Fin (m i)) = n := by
    simpa [Fintype.card_sigma] using hs
  have hcap : cap p n*(n:ℝ)^2 = p*(n:ℝ)^2 + (1-p)*n := by
    unfold cap
    rw [add_mul,sq,← mul_assoc ((1-p)/(n:ℝ)),div_mul_cancel₀ _ hn'.ne']
  have hh := F.extrema (p := p) (m := m) (Equiv.refl _) (by intro i j; rw [hF]; rfl)
    (by rw [hcard,hF,hS,sameCount_sigma]; rwa [hcap] at hc)
  rwa [hS,hcard] at hh

variable {t : ℕ} {p ε : ℝ} {H : ℝ → ℝ} {N j : ℕ → ℕ}

theorem zero_bounds (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*smallMass t (cap p (N i))) atTop (𝓝 0))
    {K : ℕ} (hK : ∀ᶠ i in atTop, cost t (N i) (j i) (cap p (N i)) = K)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, 1/((K:ℝ)+1)-ε ≤ plusRatio t H p (N i) ∧
      minusRatio t H p (N i) ≤ (1/((K:ℝ)+1))⁻¹ + ε := by
  obtain ⟨hs,hgrow,hr⟩ := balanced_shift h ht hl hu hN ((cap_tendsto p).comp hN) hd
  let m (i : ℕ) := balanced t (N i) (j i)
  let W (i : ℕ) := ∏ k, (m i k).factorial
  have hh : Tendsto (fun i ↦ ((W i:ℝ) / (N i).factorial) / movingB t H p (N i))
      atTop (𝓝 1) := by
    simpa only [W,m,Nat.cast_prod,movingB,Function.comp_apply,mul_zero,Real.exp_zero] using hr
  have hf : ∀ᶠ i in atTop, W i ≤ (K+1) * fPlus (N i) (1-p) ∧
      fMinus (N i) p * W i ≤ (K+1) * (N i).factorial := by
    filter_upwards [hs,hK,hN.eventually (eventually_gt_atTop 0),
      (hgrow (Fin.last t)).eventually (eventually_gt_atTop K)] with i hi hk hn hk'
    exact corrected_extrema (m i) (Fin.last t) hn hk' hi (cost_le_iff.mp hk.le)
  simpa only [Nat.cast_succ] using witness_bounds (Nat.succ_pos K) zero_lt_one
    (hN.eventually (movingB_pos H ht hl hu)) hh hf hε

#print axioms corrected_extrema
#print axioms zero_bounds
end
end KiwiLean.P6b.Spread
