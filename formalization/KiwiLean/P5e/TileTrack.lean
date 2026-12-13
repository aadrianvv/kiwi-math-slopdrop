import KiwiLean.P5e.TileTargets

/-! The projected times are strictly ordered because the horizontal
witnesses are strictly ordered, even in the presence of plateaus. -/
namespace KiwiLean.P5e.Spatial.Tile
noncomputable section

variable {S : Set ℝ} {f : ℝ → ℝ} {δ a b D ρ β ε : ℝ} {I : Tile} {n : ℕ}
    {X : ℝ → Plane} {z : Plane}

theorem track (hf : Short f) (hg : ¬ I.Bad S f δ)
    (hl : I.lo ≤ a) (hu : b ≤ I.hi) (hs : a + 2*D ≤ b)
    (hn : 0 < n) (hw : 0 < D) (he : δ*I.len ≤ D/n)
    (hr : Realized X S f a b ρ β z)
    (hp : 0 < ρ) (hq : 0 < β) (hm : ρ*D/n ≤ ε) (hv : β*(2*(δ*I.len)) ≤ ε) :
    segmentTest (ρ*D) ε X := by
  obtain ⟨x,hx,hnear⟩ := sample_targets hf hg hl hu hs hn hw he
  obtain ⟨E,hmono,hr⟩ := hr
  choose! t ht h₀ h₁ hxf hyf using (fun i hi ↦
    hr (x i) (hnear i hi).1 (hnear i hi).2.1 (hnear i hi).2.2.1)
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨(z.1+ρ*a,z.2+β*I.line f a),(ρ*D,β*D*I.slope f),le_rfl,
    n,(fun i ↦ (i:ℝ)/n),t,by simp,div_self hn'.ne',?_,?_⟩
  · intro i hi
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hn'.le,?_,?_⟩
    · change (((↑(i+1):ℝ)/n - i/n) * (ρ*D)) ≤ ε
      rw [Nat.cast_succ]
      exact le_trans (le_of_eq (by ring)) hm
    · by_contra ht'
      have h := hmono (ht (i+1) hi) (ht i hi.le) (le_of_not_gt ht')
      change (X (t (i+1))).1 ≤ (X (t i)).1 at h
      rw [hxf _ hi,hxf _ hi.le] at h
      linarith only [h,mul_lt_mul_of_pos_left (hx i hi) hp]
  intro i hi
  refine ⟨h₀ i hi,h₁ i hi,?_,?_⟩
  · change |(X (t i)).1 - (z.1+ρ*a + i/(n:ℝ)*(ρ*D))| ≤ ε
    rw [hxf i hi,show z.1+ρ*x i - (z.1+ρ*a + i/(n:ℝ)*(ρ*D)) =
      ρ*(x i-(a+i*D/n)) by ring,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left ((hnear i hi).2.2.2.1.trans he) hp.le).trans
      ((le_of_eq (by ring)).trans hm)
  · change |(X (t i)).2 - (z.2+β*I.line f a + i/(n:ℝ)*(β*D*I.slope f))| ≤ ε
    rw [hyf i hi,show z.2+β*f (x i) - (z.2+β*I.line f a + i/(n:ℝ)*(β*D*I.slope f)) =
      β*(f (x i)-I.line f (a+i*D/n)) by unfold line; ring,abs_mul,abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left (hnear i hi).2.2.2.2 hq.le).trans hv

#print axioms track
end
end KiwiLean.P5e.Spatial.Tile