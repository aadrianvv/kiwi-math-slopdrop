module

public import KiwiLean.P16a.Window

/-! Uniform prime cutoff and short bicycle collection in the middle range. -/

@[expose] public section
namespace KiwiLean.P16a.Window
open Finset Real Bicycle
open scoped Nat.Prime

private lemma prime_bound (y : ℕ) : π y ≤ y := by
  have hsub : Nat.primesLE y ⊆ Icc 2 y :=
    fun _ hp ↦ mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩
  have := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at this
  omega

/-- Both the ordinary edges and the small primes used in thinning fit
inside the terminal cutoff. -/
theorem reservoir {n : ℕ} {θ d : ℝ} (h : Window n d)
    (hθ : 1/3+1000*d ≤ θ) (hz : θ ≤ 1/2) :
    let x := θ-4*d
    let U := ⌊(n:ℝ)^(x-50*d)⌋₊
    n/U^2 + π ⌊(n:ℝ)^((1:ℝ)/20)⌋₊ < ⌊(n:ℝ)^(terminal x+100*d)⌋₊ := by
  intro x U
  let a := x - 51*d
  let b := 1 - 2*a
  let y := terminal x + 100*d
  have hd := h.pos
  have ha : 0 ≤ a := by unfold a x; linarith
  have hb : 0 ≤ b := by unfold b a x; linarith
  have hby : b + d ≤ y := by unfold y terminal b a x; linarith
  have hcy : 1/20 + d ≤ y := by unfold y terminal x; linarith
  have hu : (n:ℝ)^a ≤ U := by
    have := h.sep ha (y := x - 50*d) (by unfold a; linarith)
    change (n:ℝ)^a ≤ (⌊(n:ℝ)^(x-50*d)⌋₊:ℝ)
    linarith [one_le_rpow h.one ha]
  have hu' := (rpow_pos_of_pos h.npos _).trans_le hu
  have hr : ((n / U^2 : ℕ):ℝ) ≤ (n:ℝ)^b := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (rpow_nonneg (Nat.cast_nonneg n) _) hu 2) (by positivity))
    rw [← rpow_mul_natCast h.npos.le, ← rpow_add h.npos,
      show b + a * (↑(2:ℕ):ℝ) = 1 by unfold b; push_cast; ring, rpow_one]
  have hc : (π ⌊(n:ℝ)^((1:ℝ)/20)⌋₊:ℝ) ≤ (n:ℝ)^((1:ℝ)/20) :=
    (Nat.cast_le.mpr (prime_bound _)).trans (Nat.floor_le (by positivity))
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_add]
  change _ < (⌊(n:ℝ)^y⌋₊:ℝ)
  linarith only [hr,hc,h.sep hb hby,h.sep (by norm_num) hcy,
    Nat.cast_nonneg (α := ℝ) ⌊(n:ℝ)^y⌋₊]

private lemma short_length {n v s : ℕ} {θ d : ℝ} (h : Window n d)
    (hθ : 1/3+1000*d ≤ θ) (hz : θ ≤ 1/2) (hs : 0 < s) (hs' : s ≤ n.sqrt)
    (hsx : (n:ℝ)^(θ-4*d) ≤ s) (hv : v ≤ 2*n.sqrt + 2*s) :
    16 * (1 + (v:ℝ)/s) * log (2*v) ≤ (n:ℝ)^((1:ℝ)/2-θ+6*d) := by
  let e := 1/2-θ+5*d
  have hd := h.pos
  have hn : 8*n.sqrt < n := by
    have := h.sep_nat (by norm_num : (0:ℝ) ≤ 1/2) (y := 1) (by linarith [h.small])
    rwa [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt, rpow_one,
      Nat.floor_natCast] at this
  have hsum : s+v ≤ s * ⌊(n:ℝ)^e⌋₊ := by
    have hroot : (n.sqrt:ℝ) ≤ (n:ℝ)^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.nat_floor_real_sqrt_eq_nat_sqrt]
      exact Nat.floor_le (by positivity)
    have hsep := h.sep (x := 1/2-(θ-4*d)) (y := e) (by linarith) (by unfold e; linarith)
    have hmul := mul_le_mul hsx hsep.le (by positivity) (Nat.cast_nonneg s)
    rw [← mul_assoc, mul_comm _ (8:ℝ), mul_assoc, ← rpow_add h.npos,
      add_sub_cancel] at hmul
    have hprod : 8*n.sqrt ≤ s * ⌊(n:ℝ)^e⌋₊ := by
      exact_mod_cast (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 8)).trans hmul
    omega
  apply collection_length hs (by omega) hsum
  rw [show 1/2-θ+6*d-e = d by unfold e; ring]
  exact h.big (by decide)

/-- At the middle cutoff, either many terms are supported entirely by the
pool or a subfamily yields a large collection of short bicycles. -/
theorem split {n t : ℕ} {θ d : ℝ} {A : Finset ℕ} (h : Window n d)
    (hθ : 1/3+1000*d ≤ θ) (hz : θ ≤ 1/2) (ht : (n:ℝ)^θ ≤ t)
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) :
    let x := θ-4*d
    let U := ⌊(n:ℝ)^(x-50*d)⌋₊
    let w := 1/2-θ+6*d
    (∃ E ⊆ A, (n:ℝ)^x ≤ E.card ∧ ∀ i ∈ E, i.primeFactors ⊆ Nat.primesLE U) ∨
    ∃ F ⊆ A, ∃ a b C, MiddleGraph F n U a b ∧ Collection a b F C ((n:ℝ)^w) ∧
      (n:ℝ)^x ≤ C.card := by
  intro x U w
  let z := θ-2*d
  let s := ⌊(n:ℝ)^z⌋₊
  have hd := h.pos
  have hx : 0 ≤ x := by unfold x; linarith
  have hz' : 0 ≤ z := by unfold z; linarith
  have hs : 0 < s := Nat.floor_pos.mpr (one_le_rpow h.one hz')
  have hsx : (n:ℝ)^x ≤ s := by
    have hsep := h.sep hx (y := z) (by unfold x z; linarith)
    exact le_trans (by linarith [one_le_rpow h.one hx]) hsep.le
  have hs' : s ≤ n.sqrt := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.sqrt_eq_rpow]
    exact Nat.floor_mono (rpow_le_rpow_of_exponent_le h.one (by unfold z; linarith))
  have ht' : 3*s ≤ t := by
    have hsep := h.sep_nat hz' (y := θ) (by unfold z; linarith)
    have hh := Nat.floor_le_of_le ht
    unfold s
    omega
  have hu : U ≤ n.sqrt := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.sqrt_eq_rpow]
    exact Nat.floor_mono (rpow_le_rpow_of_exponent_le h.one (by unfold x; linarith))
  have hn : n ≤ U^3 := by
    have hsep := h.sep (by norm_num : (0:ℝ) ≤ 1/3) (y := x-50*d) (by unfold x; linarith)
    have hU : (n:ℝ)^((1:ℝ)/3) ≤ U :=
      le_trans (by linarith [one_le_rpow h.one (by norm_num : (0:ℝ) ≤ 1/3)]) hsep.le
    have hh := pow_le_pow_left₀ (by positivity) hU 3
    rw [← rpow_mul_natCast h.npos.le, show 1/3 * (↑(3:ℕ):ℝ) = 1 by norm_num, rpow_one] at hh
    exact_mod_cast hh
  rcases middle_split hA ha ht' hu hn hs with ⟨E,hE,hsize,hsub⟩ | ⟨F,hF,a,b,H,hv,he⟩
  · exact Or.inl ⟨E,hE,hsx.trans (Nat.cast_le.mpr hsize),hsub⟩
  obtain ⟨C,hcard,hC⟩ := collect_bicycles a b F hs le_rfl s (by omega)
  refine Or.inr ⟨F,hF,a,b,C,H,⟨hC.sub,hC.minimal,?_,hC.surplus⟩,by rwa [hcard]⟩
  intro B hB
  exact (hC.size B hB).trans (short_length h hθ hz hs hs' hsx hv)

end KiwiLean.P16a.Window
