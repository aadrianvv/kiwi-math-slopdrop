import KiwiLean.R404.ProjectionOrient
import KiwiLean.R404.FiniteRSWEquivalence

/-! # Extract a deterministic long rectangle from a crossing with unequal spans

Round the left edge inwards and the vertical interval outwards on a
mesh of spacing m. A gap of 4m leaves room for an excess width of m.
If the rounded height would be too large, the entire path already lies
in the original inner height interval. The number of tests is bounded
in terms of the ratio of the original size to the mesh spacing.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Set MeasureTheory

private theorem cell {n m C : ℕ} (hm : 0 < m) (cap : n ≤ C*m)
    {x : ℤ} (lo : 0 ≤ x) (hi : x < 64*(n : ℤ)) :
    ∃ i : Fin (64*C), ((i.val*m : ℕ) : ℤ) ≤ x ∧ x < ((i.val*m : ℕ) : ℤ) + m := by
  have lt : x.toNat < 64*C*m := by
    rw [Nat.mul_assoc]
    exact lt_of_lt_of_le (by omega : x.toNat < 64*n) (Nat.mul_le_mul_left 64 cap)
  have lower := Nat.div_mul_le_self x.toNat m
  have upper := Nat.lt_mul_div_succ x.toNat hm
  rw [Nat.mul_comm,Nat.add_mul,one_mul] at upper
  refine ⟨⟨x.toNat/m,(Nat.div_lt_iff_lt_mul hm).mpr lt⟩,?_⟩
  change ((x.toNat/m*m : ℕ) : ℤ) ≤ x ∧ x < ((x.toNat/m*m : ℕ) : ℤ) + m
  omega

private def leftEdge (n m i : ℕ) : ℤ := ((i*m : ℕ) : ℤ) - 22*(n : ℤ) + m

private def bottom (n m j k : ℕ) : ℤ :=
  if k*m + 2*m + 2 ≤ n then ((j*m : ℕ) : ℤ) - 22*(n : ℤ) else 1

private def height (n m k : ℕ) := min (k*m + 2*m + 2) n

private def tile (n m i j k : ℕ) : Set Config :=
  core (leftEdge n m i - 1) (bottom n m j k - 1) (height n m k + m) (height n m k)

private theorem in_tile {n m i j k : ℕ} {a b : Site} {ω : Config} {l h e : ℤ}
    (hn : 3 ≤ n) (he : 4*(m : ℤ) ≤ e)
    (band : h - l + e ≤ (n : ℤ)-2 ∨ (1 ≤ l ∧ h ≤ (n : ℤ)-1))
    (dist : h - l + e < b.1 - a.1)
    (P : Walk (openSites ω ∩ {z | l ≤ z.2 ∧ z.2 ≤ h}) a b)
    (X : ((i*m : ℕ) : ℤ) ≤ a.1 + 22*n ∧ a.1 + 22*n < ((i*m : ℕ) : ℤ) + m)
    (Y : ((j*m : ℕ) : ℤ) ≤ l + 22*n ∧ l + 22*n < ((j*m : ℕ) : ℤ) + m)
    (Z : ((k*m : ℕ) : ℤ) ≤ h - l ∧ h - l < ((k*m : ℕ) : ℤ) + m) :
    ω ∈ tile n m i j k := by
  let x := leftEdge n m i
  let y := bottom n m j k
  let H := height n m k
  have yfit : y ≤ l ∧ h ≤ y + (H : ℤ) - 2 := by
    unfold y H bottom height
    split <;> omega
  have xfit : a.1 ≤ x ∧ x ≤ x + ((H + m : ℕ) : ℤ) - 2 ∧
      x + ((H + m : ℕ) : ℤ) - 2 ≤ b.1 := by
    unfold x H leftEdge height
    omega
  obtain ⟨u,v,hu,hv,Q⟩ := P.cross_coord_strip Prod.fst
    (fun {_ _} edge => adjacent_first_le_add_one edge) xfit.2.1 xfit.1 xfit.2.2
  change ω ∈ core (x-1) (y-1) (H+m) H
  refine ⟨u,v,by omega,by omega,Q.mono ?_⟩
  rintro z ⟨⟨col,yl,yh⟩,xl,xh⟩
  refine ⟨col,?_⟩
  change x-1 < z.1 ∧ z.1 < x-1 + ((H+m : ℕ) : ℤ) ∧
    y-1 < z.2 ∧ z.2 < y-1 + (H : ℤ)
  omega

private theorem grid_cover {n m C : ℕ} (hm : 0 < m) (hn : 3 ≤ n) (cap : n ≤ C*m)
    {e : ℤ} (he : 4*(m : ℤ) ≤ e) :
    aligned n e ⊆ ⋃ u : Fin (64*C) × Fin (64*C) × Fin (64*C),
      tile n m u.1.val u.2.1.val u.2.2.val := by
  rintro ω ⟨a,b,l,h,al,au,ll,lu,lh,band,dist,P⟩
  obtain ⟨i,X⟩ := cell hm cap (x := a.1 + 22*n) (by omega) (by omega)
  obtain ⟨j,Y⟩ := cell hm cap (x := l + 22*n) (by omega) (by omega)
  obtain ⟨k,Z⟩ := cell hm cap (x := h - l) (by omega) (by omega)
  exact mem_iUnion.mpr ⟨(i,j,k),in_tile hn he band dist P X Y Z⟩

private theorem aligned_bound (p : Set.Icc (0 : ℝ) 1) {n m C : ℕ}
    (hm : 0 < m) (hn : 3 ≤ n) (cap : n ≤ C*m) {e : ℤ} (he : 4*(m : ℤ) ≤ e)
    {q : ℝ} (upper : ∀ h : ℕ, 3 ≤ h → h ≤ n → coreProb p (h+m) h ≤ q) :
    (siteLaw p).real (aligned n e) ≤ ((64*C : ℕ) : ℝ)^3 * q := by
  let T := Fin (64*C) × Fin (64*C) × Fin (64*C)
  let test (u : T) := tile n m u.1.val u.2.1.val u.2.2.val
  have each (u : T) : (siteLaw p).real (test u) ≤ q := by
    let H := height n m u.2.2.val
    have hp : 3 ≤ H := by unfold H height; omega
    have hu : H ≤ n := min_le_right _ _
    exact (measure_core_translate p (leftEdge n m u.1.val - 1)
      (bottom n m u.2.1.val u.2.2.val - 1) (H+m) H).trans (upper H hp hu)
  calc
    _ ≤ (siteLaw p).real (⋃ u, test u) := measureReal_mono (grid_cover hm hn cap he)
    _ ≤ ∑ u, (siteLaw p).real (test u) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : T, q := Finset.sum_le_sum (fun u _ => each u)
    _ = _ := by
      simp only [T, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- At least one deterministic height gives a crossing with excess
width m. The probability loss depends only on the mesh ratio C. -/
theorem tilted_to_rectangle (p : Set.Icc (0 : ℝ) 1) {n m C : ℕ}
    (hm : 0 < m) (hn : 3 ≤ n) (cap : n ≤ C*m) {e : ℤ} (he : 4*(m : ℤ) ≤ e)
    {δ : ℝ} (hd : 0 < δ)
    (hit : δ ≤ (siteLaw p).real (tilted (strictBox 0 0 n (20*n)) e)) :
    ∃ h : ℕ, 3 ≤ h ∧ h ≤ n ∧ δ / (8 * ((64*C : ℕ) : ℝ)^3) ≤ coreProb p (h+m) h := by
  by_contra! low
  let c := ((64*C : ℕ) : ℝ)^3
  have cp : 0 < C := by
    by_contra! h
    rw [show C = 0 by omega, zero_mul] at cap
    omega
  have pos : 0 < c := by unfold c; positivity
  have small : (siteLaw p).real (aligned n e) ≤ c * (δ / (8*c)) :=
    aligned_bound p hm hn cap he (fun h hp hu => (low h hp hu).le)
  have bound := (hit.trans (tilted_le_aligned p n (by omega))).trans
    (mul_le_mul_of_nonneg_left small (by norm_num))
  have cost : 4 * (c * (δ / (8*c))) = δ / 2 := by field_simp; ring
  linarith only [hd,bound,cost]

#print axioms tilted_to_rectangle

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
