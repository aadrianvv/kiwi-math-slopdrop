module

public import KiwiLean.P16a.UniformDirectThin

/-! Uniform direct thinning up to powers of the logarithm. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Profile

/-- At the logarithmic mesh, the direct-case thinning conclusion holds
simultaneously for all exponents in the indicated window. The number of
large support entries is allowed to grow with n. -/
theorem uniform_direct {ι : Type} [DecidableEq ι] :
    ∀ᶠ n : ℕ in atTop, let δ := log (log n) / log n
      ∀ (θ b : ℝ), 1/3 ≤ θ → θ ≤ 1 → D θ + 100*δ ≤ b → b ≤ θ-10*δ →
      ∀ (E : Finset ι) (P : ι → Finset ℕ), (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-10*δ)) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧
        (A.card:ℝ) ≤ (n:ℝ)^(b+5*δ) := by
  filter_upwards [Uniform.eventually_scale] with n hn
  intro δ θ b _ hθ hD hb E P he hp hprod
  have hδ : 0 < δ := hn.delta
  have hb' : 0 < b := by linarith only [hδ,hD,D_nonneg θ]
  have hJ : (⌈1/b⌉₊:ℝ) ≤ log n := hn.slots (by norm_num)
    (by change 2*δ ≤ b; linarith only [hδ,hD,D_nonneg θ])
  have hw (i) (hi : i ∈ E) : ∑ z ∈ P i, weight n z ≤ 1 :=
    weight_sum hn.base (fun z hz => (hp i hi z hz).1) (hprod i hi)
  choose! x y p ht using fun i hi =>
    decompose hn.base hb' (hb'.le.trans hb) (hp i hi) (hw i hi)
  obtain ⟨A,X,Y,hA,ha,hyb,hxy,hxθ,hx,hy⟩ :=
    Uniform.select hn he hθ hb x y (fun i hi => ⟨(ht i hi).x_pos,(ht i hi).x_le⟩)
      (fun i hi => ⟨(ht i hi).y_pos,(ht i hi).y_le⟩)
  have hc (i) (hi : i ∈ A) : thinningCost univ (fun j => weight n (p i j))
      (weight n (x i)) (weight n (y i)) (b-3*δ) ≤ θ-10*δ := by
    let ε := b-3*δ-D θ
    have hε : 10*δ ≤ ε := by unfold ε; linarith only [hδ,hD]
    have heq : D θ + ε = b-3*δ := by unfold ε; ring
    have t := ht i (hA hi)
    have hu := direct_thinning (T := univ) (a := fun j => weight n (p i j))
      t.y_le (fun j _ => t.p_le j) (fun j _ => weight_nonneg hn.base (t.p_pos j))
      (t.total.trans (hw i (hA hi))) t.x_le ((by positivity : 0 ≤ 10*δ).trans hε)
      (by linarith only [heq,hb,hδ])
    rwa [heq,min_eq_left hε] at hu
  obtain ⟨T,hT,ht',hs⟩ := Uniform.thin hn hJ hθ hb' ha
    (fun i hi => ht i (hA hi)) hyb hxy hxθ hx hy hc
  exact ⟨T,hT.trans hA,ht',hs⟩

end KiwiLean.P16a
