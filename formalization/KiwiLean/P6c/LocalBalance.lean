import KiwiLean.P6c.SectorSum
import Mathlib

/-! The discrete local gain for the Fishburn–Trotter sector sums. -/
namespace KiwiLean.P6c.Local
open Finset
noncomputable section

variable {A : Type} [DecidableEq A]

def move (d : A → ℕ) (x y z : A) : ℕ :=
  if z = x then d x - 1 else if z = y then d y + 1 else d z

def sizes (d : A → ℕ) (M : List A) : List A → List ℕ
  | [] => []
  | a::L => let T := a::M; (T.length + T.toFinset.sup d)::sizes d T L

def price (d : A → ℕ) (M L : List A) := (sizes d M L).sum

private theorem price_cons (d : A → ℕ) (M L : List A) (a : A) :
    price d M (a::L) = (a::M).length + (a::M).toFinset.sup d + price d (a::M) L := by
  simp [price, sizes]

private theorem max_pair (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x) (S : Finset A) :
    S.sup (move d x y) + S.sup (move d x y ∘ Equiv.swap x y) ≤
      S.sup d + S.sup (d ∘ Equiv.swap x y) := by
  let k := d x - d y - 1
  let τ := Equiv.swap x y
  have hxy : x ≠ y := by intro e; subst y; omega
  have he : k + d y + 1 = d x := by dsimp [k]; omega
  have lin (z : A) : (k+1)*move d x y z = k*d z + d (τ z) := by
    by_cases hz : z=x
    · subst z
      simp only [move, ite_true, τ, Equiv.swap_apply_left]
      rw [← he, Nat.add_sub_cancel]
      ring
    by_cases hy : z=y
    · subst z
      simp only [move, ite_eq_right hxy.symm, ite_true, τ, Equiv.swap_apply_right]
      rw [← he]
      ring
    simp only [move, ite_eq_right hz, ite_eq_right hy, τ, Equiv.swap_apply_of_ne_of_ne hz hy]
    ring
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz,hz'⟩ := Finset.exists_max_image S (move d x y) hs
    obtain ⟨w,hw,hw'⟩ := Finset.exists_max_image S (move d x y ∘ τ) hs
    refine le_trans (Nat.add_le_add (Finset.sup_le hz') (Finset.sup_le hw')) ?_
    change move d x y z + move d x y (τ w) ≤ S.sup d + S.sup (d ∘ τ)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    calc
      (k+1)*(move d x y z + move d x y (τ w)) =
          k*d z + d (τ z) + (k*d (τ w) + d w) := by rw [Nat.mul_add, lin, lin]; simp [τ]
      _ ≤ k*S.sup d + S.sup (d ∘ τ) + (k*S.sup (d ∘ τ) + S.sup d) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k (Finset.le_sup (f:=d) hz))
          (Finset.le_sup (f:=d ∘ τ) hz)) (Nat.add_le_add
          (Nat.mul_le_mul_left k (Finset.le_sup (f:=d ∘ τ) hw)) (Finset.le_sup (f:=d) hw))
      _ = (k+1)*(S.sup d + S.sup (d ∘ τ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private theorem price_pair (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x) (L : List A) :
    ∀ M, price (move d x y) M L + price (move d x y ∘ Equiv.swap x y) M L ≤
      price d M L + price (d ∘ Equiv.swap x y) M L := by
  induction L with
  | nil => simp [price, sizes]
  | cons a L ih =>
    intro M
    have H := max_pair d x y h (a::M).toFinset
    have G := ih (a::M)
    simp only [price_cons]
    omega

private theorem price_pair_strict (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x) (L : List A) :
    price (move d x y) [] (x::y::L) + price (move d x y ∘ Equiv.swap x y) [] (x::y::L) <
      price d [] (x::y::L) + price (d ∘ Equiv.swap x y) [] (x::y::L) := by
  have hxy : x ≠ y := by intro e; subst y; omega
  have H := max_pair d x y h [x].toFinset
  have J : [y,x].toFinset.sup (move d x y) + [y,x].toFinset.sup (move d x y ∘ Equiv.swap x y) <
      [y,x].toFinset.sup d + [y,x].toFinset.sup (d ∘ Equiv.swap x y) := by
    simp [Finset.sup_insert, move, hxy.symm]
    change max (d y + 1) (d x - 1) + max (d x - 1) (d y + 1) <
      max (d y) (d x) + max (d x) (d y)
    omega
  have G := price_pair d x y h L [y,x]
  simp only [price_cons]
  omega

private theorem price_map (d : A → ℕ) (f : A → A) (L : List A) : ∀ M : List A,
    price d (M.map f) (L.map f) = price (d ∘ f) M L := by
  have H (S : List A) : (S.map f).toFinset.sup d = S.toFinset.sup (d ∘ f) := by
    induction S with
    | nil => simp
    | cons a S ih => simp only [List.map_cons, List.toFinset_cons, Finset.sup_insert, ih,
        Function.comp_apply]
  induction L with
  | nil => simp [price, sizes]
  | cons a L ih =>
    intro M
    rw [List.map_cons, price_cons, price_cons, ← List.map_cons, List.length_map, H, ih]

variable [Fintype A]

private theorem starts_two (x y : A) (hxy : x ≠ y) :
    ∃ (σ : CenterPermutation A) (L : List A), List.ofFn σ = x::y::L := by
  have hr : 2 ≤ Fintype.card A := by simpa [hxy] using Finset.card_le_univ ({x,y} : Finset A)
  let i : Fin (Fintype.card A) := ⟨0,by omega⟩
  let j : Fin (Fintype.card A) := ⟨1,by omega⟩
  let e := (Fintype.equivFin A).symm
  let f := e.trans (Equiv.swap (e i) x)
  have hf : f i = x := by simp [f]
  have hne : x ≠ f j := by rw [← hf]; exact fun h => (show i ≠ j by simp [i,j]) (f.injective h)
  let σ := f.trans (Equiv.swap (f j) y)
  have hx : σ i = x := by
    change Equiv.swap (f j) y (f i) = x
    rw [hf, Equiv.swap_apply_of_ne_of_ne hne hxy]
  have hy : σ j = y := by simp [σ]
  have aux {n : ℕ} (hn : 2 ≤ n) (g : Fin n → A)
      (h0 : g ⟨0,by omega⟩ = x) (h1 : g ⟨1,by omega⟩ = y) :
      ∃ L, List.ofFn g = x::y::L := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        rw [List.ofFn_succ, List.ofFn_succ, ← h0, ← h1]
        exact ⟨_,rfl⟩
  exact ⟨σ,aux hr σ hx hy⟩

def J (d : A → ℕ) := ∑ σ : CenterPermutation A, price d [] (List.ofFn σ)

private theorem J_swap (d : A → ℕ) (x y : A) : J (d ∘ Equiv.swap x y) = J d := by
  let e : CenterPermutation A ≃ CenterPermutation A :=
    Equiv.equivCongr (Equiv.refl _) (Equiv.swap x y)
  unfold J
  refine Fintype.sum_equiv e _ _ ?_
  intro σ
  rw [← price_map d (Equiv.swap x y), List.map_nil, List.map_ofFn]
  rfl

theorem first_order_gap (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x) :
    J (move d x y) + 1 ≤ J d := by
  have H : J (move d x y) + J (move d x y ∘ Equiv.swap x y) < J d + J (d ∘ Equiv.swap x y) := by
    unfold J
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun σ _ => price_pair d x y h (List.ofFn σ) []) ?_
    obtain ⟨σ,L,hL⟩ := starts_two x y (by intro e; subst y; omega)
    refine ⟨σ,Finset.mem_univ _,?_⟩
    rw [hL]
    exact price_pair_strict d x y h L
  rw [J_swap, J_swap] at H
  omega

/-- A deterministic uniform second-order error bound. -/
def K (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 2 * (K C n + C * (((n:ℝ) + 1) * C))

private def H (M : ℝ) (L : List ℕ) := (L.length:ℝ)*M - (L.sum:ℝ)

private def R (M : ℝ) (L : List ℕ) :=
  M^2 * (M^L.length * (L.prod:ℝ)⁻¹) - M^2 - M * H M L

private theorem H_cons (M : ℝ) (a : ℕ) (L : List ℕ) :
    H M (a::L) = M - a + H M L := by
  simp only [H, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_succ]
  ring

private theorem R_cons (M : ℝ) (a : ℕ) (L : List ℕ) (ha : (a:ℝ) ≠ 0) :
    R M (a::L) = (M/a) * (R M L + (M-a)*H M (a::L)) := by
  simp only [R, H_cons, List.length_cons, List.prod_cons, Nat.cast_mul, mul_inv_rev, pow_succ]
  field_simp
  ring

/-- Error estimate for arbitrary finite denominator lists, including repeats. -/
private theorem uniform_error (M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C) (hMC : 2*C ≤ M)
    (L : List ℕ) (hL : ∀ a ∈ L, |(a:ℝ)-M| ≤ C) :
    |H M L| ≤ (L.length:ℝ)*C ∧ |R M L| ≤ K C L.length := by
  induction L with
  | nil => simp [H, R, K]
  | cons a L ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp hL
    obtain ⟨h1,h2⟩ := ih ht
    have hδ : |M-(a:ℝ)| ≤ C := by rw [abs_sub_comm]; exact hl
    have ha : 0 < (a:ℝ) := by linarith [(abs_le.mp hl).1]
    have hrat : |M/(a:ℝ)| ≤ 2 := by
      rw [abs_of_pos (div_pos hM ha), div_le_iff₀ ha]
      linarith [(abs_le.mp hl).1]
    have hH : |H M (a::L)| ≤ (((L.length:ℝ)+1)*C) := by
      rw [H_cons]
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨by simpa using hH, ?_⟩
    rw [R_cons M a L ha.ne', List.length_cons, K, abs_mul]
    refine mul_le_mul hrat ?_ (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul hδ hH (abs_nonneg _) hC

omit [Fintype A] in
private theorem sizes_length (d : A → ℕ) (L : List A) :
    ∀ M, (sizes d M L).length = L.length := by
  induction L with
  | nil => simp [sizes]
  | cons a L ih => simp [sizes, ih]

omit [Fintype A] in
private theorem sizes_bound (d : A → ℕ) {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B)
    (r : ℕ) (L : List A) : ∀ T : List A, T.length + L.length ≤ r →
      ∀ a ∈ sizes d T L, |(a:ℝ)-M| ≤ B+r := by
  induction L with
  | nil => simp [sizes]
  | cons a L ih =>
    intro T hT
    have htr : (a::T).length + L.length ≤ r := by simp only [List.length_cons] at *; omega
    rw [sizes, List.forall_mem_cons]
    refine ⟨?_,ih _ htr⟩
    let S := (a::T).toFinset
    obtain ⟨b,hb,hb'⟩ := Finset.exists_max_image S d ⟨a,by simp [S]⟩
    have hmm : (a::T).toFinset.sup d = d b :=
      le_antisymm (Finset.sup_le hb') (Finset.le_sup (f:=d) hb)
    have hle : ((a::T).length:ℝ) ≤ r := by exact_mod_cast (show (a::T).length ≤ r by omega)
    rw [hmm, Nat.cast_add, abs_le]
    constructor <;> linarith [(abs_le.mp (hd b)).1,(abs_le.mp (hd b)).2,
      Nat.cast_nonneg (α:=ℝ) (a::T).length, Nat.cast_nonneg (α:=ℝ) r]

def W (d : A → ℕ) : ℝ :=
  ∑ σ : CenterPermutation A, ((sizes d [] (List.ofFn σ)).prod : ℝ)⁻¹

/-- M² times the error of the scaled expansion of the unaveraged sector sum. -/
theorem W_error (d : A → ℕ) {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B)
    (hM : 0 < M) (hB : 0 ≤ B) (hMC : 2*(B + Fintype.card A) ≤ M) :
    |M^2 * (M^(Fintype.card A) * W d) -
      (Fintype.card (CenterPermutation A):ℝ)*M^2 -
      M * ((Fintype.card (CenterPermutation A):ℝ)*((Fintype.card A:ℝ)*M) - J d)| ≤
        (Fintype.card (CenterPermutation A):ℝ)*K (B + Fintype.card A) (Fintype.card A) := by
  let L (σ : CenterPermutation A) := sizes d [] (List.ofFn σ)
  have he (σ : CenterPermutation A) : (L σ).length = Fintype.card A := by
    simp [L, sizes_length]
  have hb (σ : CenterPermutation A) : |R M (L σ)| ≤ K (B + Fintype.card A) (Fintype.card A) := by
    have H₀ := (uniform_error M (B + Fintype.card A) hM (by positivity) hMC (L σ)
      (sizes_bound d hd (Fintype.card A) (List.ofFn σ) [] (by simp))).2
    rwa [he] at H₀
  have Hs : |∑ σ : CenterPermutation A, R M (L σ)| ≤
      (Fintype.card (CenterPermutation A):ℝ) * K (B + Fintype.card A) (Fintype.card A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => hb σ))
  simp only [R, H, he, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at Hs
  unfold W J price
  rw [Nat.cast_sum]
  rw [mul_left_comm (Fintype.card A:ℝ) (Fintype.card (CenterPermutation A):ℝ) M] at Hs
  exact Hs

omit [Fintype A] in
theorem move_box (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x)
    {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B) :
    ∀ a, |(move d x y a:ℝ)-M| ≤ B := by
  intro a
  by_cases ha : a = x ∨ a = y
  · have H : d y ≤ move d x y a ∧ move d x y a ≤ d x := by
      rcases ha with rfl | rfl <;> unfold move <;> split_ifs <;> omega
    have H₁ : (d y:ℝ) ≤ move d x y a := by exact_mod_cast H.1
    have H₂ : (move d x y a:ℝ) ≤ d x := by exact_mod_cast H.2
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hd y)).1,(abs_le.mp (hd x)).2]
  · simpa only [move, ite_eq_right (not_or.mp ha).1, ite_eq_right (not_or.mp ha).2] using hd a

theorem move_feasible (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x)
    {N : ℕ} (hN : ∀ a, d a ≤ N) :
    (∑ a, move d x y a) = ∑ a, d a ∧ ∀ a, move d x y a ≤ N := by
  have hxy : x ≠ y := by intro e; subst y; omega
  constructor
  · have hh (a : A) : move d x y a + (if a=x then 1 else 0) = d a + (if a=y then 1 else 0) := by
      by_cases hx : a=x
      · subst a; simp [move, hxy]; omega
      by_cases hy : a=y
      · subst a; simp [move, hxy.symm]
      simp [move, hx, hy]
    have hs : (∑ a, (move d x y a + (if a=x then 1 else 0))) =
        ∑ a, (d a + (if a=y then 1 else 0)) := Finset.sum_congr rfl (fun a _ => hh a)
    simpa [Finset.sum_add_distrib] using hs
  · intro a
    have hx := hN x
    have ha := hN a
    unfold move
    split_ifs <;> omega

/-- Sufficient local threshold; not a threshold for the global classification. -/
def onset (r : ℕ) (B : ℝ) := max (2 * (B + r)) (2 * (r.factorial:ℝ) * K (B + r) r)

/-- A unit transfer strictly improves the sector sum, uniformly in the fixed box. -/
theorem local_gain (d : A → ℕ) (x y : A) (h : d y + 2 ≤ d x)
    {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B) (hB : 0 ≤ B)
    (hon : onset (Fintype.card A) B < M) :
    W d < W (move d x y) := by
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hon
  have hM : 0 < M := lt_of_le_of_lt (by positivity) hl
  have hp : Fintype.card (CenterPermutation A) = (Fintype.card A).factorial := by
    simpa [CenterPermutation] using Fintype.card_equiv (Fintype.equivFin A).symm
  rw [← hp] at hu
  have h1 := (abs_le.mp (W_error d hd hM hB hl.le)).2
  have h2 := (abs_le.mp (W_error _ (move_box d x y h hd) hM hB hl.le)).1
  have hj : (J (move d x y):ℝ) + 1 ≤ J d := by
    exact_mod_cast first_order_gap d x y h
  have h3 := mul_le_mul_of_nonneg_left hj hM.le
  by_contra! hbad
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad
    (pow_nonneg hM.le (Fintype.card A))) (sq_nonneg M)
  linarith only [hu,h1,h2,h3,h4]

theorem local_max_balanced (d : A → ℕ) {N : ℕ} (hN : ∀ a, d a ≤ N)
    {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B) (hB : 0 ≤ B)
    (hon : onset (Fintype.card A) B < M)
    (opt : ∀ u : A → ℕ, (∑ a, u a) = (∑ a, d a) → (∀ a, u a ≤ N) →
      (∀ a, |(u a:ℝ)-M| ≤ B) → W u ≤ W d) :
    ∀ x y, d x ≤ d y + 1 := by
  intro x y
  by_contra! h
  have hg : d y + 2 ≤ d x := by omega
  obtain ⟨hs,hb⟩ := move_feasible d x y hg hN
  exact (not_lt_of_ge (opt _ hs hb (move_box d x y hg hd))) (local_gain d x y hg hd hB hon)

variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem sizes_eq (N : A → Finset B) (L : List A) : ∀ T,
    sizes (fun a => (N a).card) T L = prefixDegreeSizes N T L := by
  induction L with
  | nil => simp [sizes, prefixDegreeSizes]
  | cons a L ih => simp [sizes, prefixDegreeSizes, ih]

theorem layer_fraction_eq_W (N : A → Finset B)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) :
    (layerExtensionCount N:ℝ)/(Fintype.card (A ⊕ B)).factorial =
      W (fun a => (N a).card) := by
  have H₀ := congrArg (fun q : ℚ => (q:ℝ)) (nested_layerExtension_fraction N hn)
  unfold W
  simp only [sizes_eq]
  push_cast at H₀
  rw [H₀]
  refine Finset.sum_congr rfl ?_
  intro σ _
  apply congrArg Inv.inv
  generalize prefixDegreeSizes N [] (List.ofFn σ) = L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, Nat.cast_mul]
    rw [show ((a:ℚ):ℝ) = (a:ℝ) by norm_cast]

/-- A shortest violating pair is at the two plateau boundaries needed to stay sorted. -/
theorem sorted_transfer {r : ℕ} (d : Fin r → ℕ) (hd : Antitone d)
    (bad : ∃ a b, d b + 2 ≤ d a) : ∃ x y, d y + 2 ≤ d x ∧ Antitone (move d x y) := by
  let S : Finset (Fin r × Fin r) := univ.filter (fun p => d p.2 + 2 ≤ d p.1)
  have mem (i j : Fin r) : (i,j) ∈ S ↔ d j + 2 ≤ d i := by simp [S]
  obtain ⟨a,b,hab⟩ := bad
  obtain ⟨⟨x,y⟩,hxy,hmin⟩ := Finset.exists_min_image S (fun p => p.2.val - p.1.val)
    ⟨(a,b),(mem a b).mpr hab⟩
  have hg := (mem x y).mp hxy
  have hlt : x < y := by
    by_contra! hn
    have H := hd hn
    omega
  have high (j : Fin r) (hj : x < j) : d j < d x := by
    by_contra! hn
    have H := hmin (j,y) ((mem j y).mpr (hg.trans hn))
    change y.val - x.val ≤ y.val - j.val at H
    omega
  have low (i : Fin r) (hi : i < y) : d y < d i := by
    by_contra! hn
    have H := hmin (x,i) ((mem x i).mpr (by omega))
    change y.val - x.val ≤ i.val - x.val at H
    omega
  refine ⟨x,y,hg,?_⟩
  intro i j hij
  rcases lt_or_eq_of_le hij with hij' | rfl
  · by_cases hi : i=x
    · subst i
      have H := high j hij'
      by_cases hj : j=y
      · subst j
        simp [move,hlt.ne']
        omega
      simp [move,hij'.ne',hj]
      omega
    by_cases hj : j=y
    · subst j
      have H := low i hij'
      simp [move,hi,hij'.ne,hlt.ne']
      omega
    have hj' : move d x y j ≤ d j := by
      by_cases h : j=x
      · subst j; simp [move]
      simp [move,h,hj]
    have hi' : d i ≤ move d x y i := by
      by_cases h : i=y
      · subst i; simp [move,hlt.ne']
      simp [move,h,hi]
    exact hj'.trans ((hd hij).trans hi')
  · exact le_rfl

theorem sorted_local_max_balanced {r N : ℕ} (d : Fin r → ℕ) (hs : Antitone d)
    (hN : ∀ a, d a ≤ N) {M B : ℝ} (hd : ∀ a, |(d a:ℝ)-M| ≤ B)
    (hB : 0 ≤ B) (hon : onset r B < M)
    (opt : ∀ u : Fin r → ℕ, Antitone u → (∑ a, u a) = (∑ a, d a) → (∀ a, u a ≤ N) →
      (∀ a, |(u a:ℝ)-M| ≤ B) → W u ≤ W d) :
    ∀ a b, d a ≤ d b + 1 := by
  intro a b
  by_contra! h
  obtain ⟨x,y,hg,hmono⟩ := sorted_transfer d hs ⟨a,b,by omega⟩
  obtain ⟨he,hc⟩ := move_feasible d x y hg hN
  have hon' : onset (Fintype.card (Fin r)) B < M := by simpa using hon
  exact (not_lt_of_ge (opt _ hmono he hc (move_box d x y hg hd))) (local_gain d x y hg hd hB hon')

/-- Two decreasing balanced vectors with the same sum agree coordinatewise. -/
theorem balanced_unique {r : ℕ} (d u : Fin r → ℕ) (hd : Antitone d) (hu : Antitone u)
    (bd : ∀ i j, d i ≤ d j + 1) (bu : ∀ i j, u i ≤ u j + 1)
    (he : (∑ i, d i) = ∑ i, u i) : d = u := by
  have cmp (f g : Fin r → ℕ) (hf : Antitone f) (hg : Antitone g)
      (bf : ∀ i j, f i ≤ f j + 1) (bg : ∀ i j, g i ≤ g j + 1)
      (hs : (∑ i, f i) = ∑ i, g i) (i : Fin r) : g i ≤ f i := by
    by_contra! hi
    refine (ne_of_lt ?_) hs
    refine Finset.sum_lt_sum ?_ ⟨i,mem_univ _,hi⟩
    intro j _
    rcases le_total j i with hj | hj
    · have h1 := bf j i
      have h2 := hg hj
      omega
    · have h1 := hf hj
      have h2 := bg i j
      omega
  funext i
  exact le_antisymm (cmp u d hu hd bu bd he.symm i) (cmp d u hd hu bd bu he i)

#print axioms balanced_unique
#print axioms sorted_local_max_balanced
#print axioms local_gain
#print axioms local_max_balanced
#print axioms layer_fraction_eq_W
end
end KiwiLean.P6c.Local
