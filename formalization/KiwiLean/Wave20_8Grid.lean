import KiwiLean.Wave20_8
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The finite-strip transfer for Ku's grid conjecture (Wave 20.8)

The transfer is due to Kuo-Han Ku, *Monochromatic k in a row*,
arXiv:2606.12880, Theorem 3.8 and Corollary 3.9. Holes, rather than
occupied sites, are counted here. The modular obstruction is from
`Wave20_8`.
-/
namespace KiwiLean.Wave20_8Grid
open Finset
open KiwiLean.Wave20_8

def rowCount (B : ℕ → ℕ → ℕ) (k x b : ℕ) : ℕ :=
  ∑ j ∈ range k, B x (b+j)

def colCount (B : ℕ → ℕ → ℕ) (k a y : ℕ) : ℕ :=
  ∑ j ∈ range k, B (a+j) y

def boxCount (B : ℕ → ℕ → ℕ) (w h : ℕ) : ℕ :=
  ∑ y ∈ range h, colCount B w 0 y

private lemma rigid_sum {f : ℕ → ℕ} {m c : ℕ}
    (h : ∀ i < m, c ≤ f i) (hs : ∑ i ∈ range m, f i = m*c) :
    ∀ i < m, f i = c := by
  intro i hi
  by_contra he
  have hh : c < f i := by have := h i hi; omega
  have lt : (∑ _j ∈ range m, c) < ∑ j ∈ range m, f j :=
    sum_lt_sum (fun j hj => h j (mem_range.mp hj)) ⟨i,mem_range.mpr hi,hh⟩
  simp [hs] at lt

private lemma roll {f : ℕ → ℕ} (b k : ℕ) :
    (∑ j ∈ range k, f (b+j)) + f (b+k) =
      f b + ∑ j ∈ range k, f (b+1+j) := by
  rw [← sum_range_succ, sum_range_succ']
  simp [Nat.add_comm, Nat.add_left_comm]

private theorem strip_rigidity {B : ℕ → ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (hc : ∀ y < 2*k-1, 2 ≤ colCount B k 0 y)
    (hr : ∀ x < k, ∀ b < k, 2 ≤ rowCount B k x b)
    (hs : boxCount B k (2*k-1) = (2*k-1)*2) :
    (∀ y < 2*k-1, colCount B k 0 y = 2) ∧
    (∀ x < k, ∀ b < k, rowCount B k x b = 2) ∧
    (∀ x < k, ∀ b < k-1, B x (b+k) = B x b) := by
  have cols := rigid_sum hc hs
  have rows : ∀ x < k, ∀ b < k, rowCount B k x b = 2 := by
    intro x hx b hb
    apply rigid_sum (fun u hu => hr u hu b hb) _ x hx
    unfold rowCount
    rw [sum_comm]
    have e (j) (hj : j ∈ range k) : (∑ u ∈ range k, B u (b+j)) = 2 := by
      have := mem_range.mp hj
      simpa [colCount] using cols (b+j) (by omega)
    rw [sum_congr rfl e]
    simp
  refine ⟨cols,rows,?_⟩
  intro x hx b hb
  have h := roll (f := B x) b k
  change rowCount B k x b + B x (b+k) =
    B x b + rowCount B k x (b+1) at h
  rw [rows x hx b (by omega), rows x hx (b+1) (by omega)] at h
  omega


def StripOK (B : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ x y, B x y ≤ 1) ∧
  (∀ y < 2*k-1, 2 ≤ colCount B k 0 y) ∧
  (∀ x < k, ∀ b < k, 2 ≤ rowCount B k x b) ∧
  (∀ b < k, 2 ≤ ∑ j ∈ range k, B j (b+j)) ∧
  (∀ b < k, 2 ≤ ∑ j ∈ range k, B j (b+(k-1-j)))

private def torusHoles (B : ℕ → ℕ → ℕ) (k : ℕ) [NeZero k] :
    Finset (Point k) :=
  univ.filter (fun p => B p.1.val p.2.val = 1)

private lemma selector_sum {B : ℕ → ℕ} (hB : ∀ i, B i ≤ 1) (k : ℕ) :
    ((range k).filter (fun j => B j = 1)).card = ∑ j ∈ range k, B j := by
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · exact h.symm
  · have := hB j
    omega

private lemma period_value {B : ℕ → ℕ → ℕ} {k : ℕ}
    (period : ∀ x < k, ∀ b < k-1, B x (b+k) = B x b)
    {x y : ℕ} (hx : x < k) (hy : y < 2*k-1) : B x (y%k) = B x y := by
  by_cases h : y < k
  · rw [Nat.mod_eq_of_lt h]
  · have b : y-k < k-1 := by omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : y-k<k)]
    have he := period x hx (y-k) b
    simpa [Nat.sub_add_cancel (by omega : k ≤ y)] using he.symm

private lemma sample_hits {k : ℕ} [NeZero k] {B : ℕ → ℕ → ℕ}
    (hB : ∀ x y, B x y ≤ 1)
    (period : ∀ x < k, ∀ b < k-1, B x (b+k) = B x b)
    (dx dy : ℕ → ℕ) (d : Direction) (i : ZMod k)
    (hx : ∀ j < k, dx j < k) (hy : ∀ j < k, dy j < 2*k-1)
    (hd : ∀ j < k, level d ((dx j : ZMod k), (dy j : ZMod k)) = i)
    (hi : Set.InjOn (fun j => ((dx j : ZMod k), (dy j : ZMod k))) ↑(range k)) :
    (∑ j ∈ range k, B (dx j) (dy j)) ≤ hits (torusHoles B k) d i := by
  let e (j : ℕ) : Point k := ((dx j : ZMod k),(dy j : ZMod k))
  let s := (range k).filter (fun j => B (dx j) (dy j) = 1)
  have hc : s.card = (s.image e).card :=
    (card_image_of_injOn (hi.mono (filter_subset _ _))).symm
  rw [← selector_sum (fun j => hB (dx j) (dy j)), show ((range k).filter _) = s by rfl, hc]
  apply card_le_card
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hj,hB⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  have hxz : (dx j : ZMod k).val = dx j := ZMod.val_natCast_of_lt (hx j hj')
  have hyz : (dy j : ZMod k).val = dy j % k := ZMod.val_natCast _ _
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,hd j hj'⟩
  change B (dx j : ZMod k).val (dy j : ZMod k).val = 1
  rwa [hxz,hyz,period_value period (hx j hj') (hy j hj')]

private theorem torus_of_minimal_strip {k : ℕ} [NeZero k] {B : ℕ → ℕ → ℕ}
    (h : StripOK B k) (hs : boxCount B k (2*k-1) = (2*k-1)*2) :
    TwoHit (torusHoles B k) ∧ (torusHoles B k).card = 2*k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨hB,hc,hr,hminus,hplus⟩ := h
  obtain ⟨cols,rows,period⟩ := strip_rigidity hk hc hr hs
  have ivx (dy : ℕ → ℕ) :
      Set.InjOn (fun j : ℕ => ((j : ZMod k),(dy j : ZMod k))) ↑(range k) := by
    intro x hx y hy e
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx),
      ZMod.val_natCast_of_lt (mem_range.mp hy)] using congrArg (fun p : Point k => p.1.val) e
  have ivy (dx : ℕ → ℕ) :
      Set.InjOn (fun j : ℕ => ((dx j : ZMod k),(j : ZMod k))) ↑(range k) := by
    intro x hx y hy e
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx),
      ZMod.val_natCast_of_lt (mem_range.mp hy)] using congrArg (fun p : Point k => p.2.val) e
  constructor
  · intro d i
    cases d with
    | row =>
      exact (by simpa [rowCount] using hr i.val (ZMod.val_lt i) 0 hk :
        2 ≤ ∑ j ∈ range k, B i.val j).trans
        (sample_hits hB period (fun _ => i.val) id .row i
          (fun _ _ => ZMod.val_lt _) (fun j hj => by dsimp; omega)
          (fun _ _ => ZMod.natCast_zmod_val _) (ivy _))
    | col =>
      have hib := ZMod.val_lt i
      exact (by simpa [colCount] using hc i.val (by omega) :
        2 ≤ ∑ j ∈ range k, B j i.val).trans
        (sample_hits hB period id (fun _ => i.val) .col i
          (fun _ hj => hj) (fun _ _ => by omega)
          (fun _ _ => ZMod.natCast_zmod_val _) (ivx _))
    | minus =>
      let b := (-i).val
      have hb : b < k := ZMod.val_lt _
      exact (hminus b hb).trans
        (sample_hits hB period id (fun j => b+j) .minus i
          (fun _ hj => hj) (fun j hj => by omega)
          (fun j _ => by
            simp only [level,id_eq,Nat.cast_add,b,ZMod.natCast_zmod_val]; ring)
          (ivx _))
    | plus =>
      let b := (i+1).val
      have hb : b < k := ZMod.val_lt _
      exact (hplus b hb).trans
        (sample_hits hB period id (fun j => b+(k-1-j)) .plus i
          (fun _ hj => hj) (fun j hj => by omega)
          (fun j hj => by
            have he := congrArg (fun a : ℕ => (a : ZMod k))
              (show (k-1-j)+j+1=k by omega)
            simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at he
            simp only [level,id_eq,Nat.cast_add,b,ZMod.natCast_zmod_val]
            linear_combination he)
          (ivx _))
  · have sum_rows : (torusHoles B k).card =
        ∑ i : ZMod k, hits (torusHoles B k) .row i :=
      card_eq_sum_card_fiberwise (s := torusHoles B k) (t := univ)
       (f := level .row) (fun _ _ => mem_univ _)
    have row_exact (i : ZMod k) : hits (torusHoles B k) .row i = 2 := by
      let S := (range k).filter (fun j => B i.val j = 1)
      let f (j : ℕ) : Point k := (i,(j : ZMod k))
      have hf : Set.InjOn f ↑S := by
        intro x hx y hy ex
        have hx := mem_range.mp (mem_filter.mp hx).1
        have hy := mem_range.mp (mem_filter.mp hy).1
        simpa [f,ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy]
          using congrArg (fun p : Point k => p.2.val) ex
      have hset : (torusHoles B k).filter (fun p => level .row p = i) = S.image f := by
        apply Finset.ext
        intro p
        rw [mem_filter,mem_image]
        constructor
        · intro hp
          have hpB := (mem_filter.mp hp.1).2
          have he : p.1 = i := hp.2
          refine ⟨p.2.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩,?_⟩
          · simpa [he] using hpB
          · exact Prod.ext he.symm (ZMod.natCast_zmod_val _)
        · rintro ⟨j,hj,rfl⟩
          obtain ⟨hj,hBj⟩ := mem_filter.mp hj
          refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
          change B i.val (j : ZMod k).val = 1
          rwa [ZMod.val_natCast_of_lt (mem_range.mp hj)]
      rw [hits,hset,card_image_of_injOn hf]
      unfold S
      rw [selector_sum (hB i.val)]
      simpa [rowCount] using rows i.val (ZMod.val_lt i) 0 hk
    simp [row_exact,ZMod.card] at sum_rows
    omega

/-- Ku's sharp local block upper bound in hole form: every admissible strip
of height `k` and width `2*k-1` has an extra hole when `3 ∣ k`. -/
theorem extra_hole_in_strip {k : ℕ} [NeZero k] (h3 : 3 ∣ k) {B : ℕ → ℕ → ℕ}
    (h : StripOK B k) : (2*k-1)*2+1 ≤ boxCount B k (2*k-1) := by
  have base : (2*k-1)*2 ≤ boxCount B k (2*k-1) := by
    unfold boxCount
    simpa using sum_le_sum (s:=range (2*k-1))
      (fun j hj => h.2.1 j (mem_range.mp hj))
  by_contra! hbad
  obtain ⟨tw, hc⟩ := torus_of_minimal_strip h (by omega)
  have lb := two_hit_lower_bound h3 (torusHoles B k) tw
  omega

#print axioms extra_hole_in_strip


/-- The four unoriented directions of length-`k` segments inside a finite grid.
Values one represent holes. Bounds on the ambient grid are explicit. -/
def GridOK (B : ℕ → ℕ → ℕ) (k w h : ℕ) : Prop :=
  (∀ x y, B x y ≤ 1) ∧
  (∀ a y, a+k ≤ w → y < h → 2 ≤ colCount B k a y) ∧
  (∀ x b, x < w → b+k ≤ h → 2 ≤ rowCount B k x b) ∧
  (∀ a b, a+k ≤ w → b+k ≤ h → 2 ≤ ∑ j ∈ range k, B (a+j) (b+j)) ∧
  (∀ a b, a+k ≤ w → b+k ≤ h → 2 ≤ ∑ j ∈ range k, B (a+j) (b+(k-1-j)))

private lemma sum_tiles (f : ℕ → ℕ) (d t : ℕ) :
    (∑ i ∈ range (d*t), f i) =
      ∑ b ∈ range t, ∑ i ∈ range d, f (d*b+i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private lemma box_tiles (B : ℕ → ℕ → ℕ) (k w s t : ℕ) :
    boxCount B (k*s) (w*t) =
      ∑ j ∈ range t, ∑ i ∈ range s,
        boxCount (fun x y => B (k*i+x) (w*j+y)) k w := by
  unfold boxCount colCount
  simp only [zero_add]
  rw [sum_tiles (fun y => ∑ x ∈ range (k*s), B x y) w t]
  apply sum_congr rfl
  intro j _
  simp_rw [sum_tiles (fun x => B x _) k s]
  rw [sum_comm (s:=range w) (t:=range s)]

private lemma strip_from_tiles {B : ℕ → ℕ → ℕ} {k s t : ℕ}
    (h : GridOK B k (k*s) ((2*k-1)*t)) {i j : ℕ} (hi : i < s) (hj : j < t) :
    StripOK (fun x y => B (k*i+x) ((2*k-1)*j+y)) k := by
  obtain ⟨hb,hc,hr,hd,ha⟩ := h
  have E : k*i+k ≤ k*s := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hi)
  have D : (2*k-1)*j+(2*k-1) ≤ (2*k-1)*t := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2*k-1) (Nat.succ_le_of_lt hj)
  refine ⟨fun _ _ => hb _ _, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simpa only [colCount,zero_add] using hc (k*i) ((2*k-1)*j+y) E (by omega)
  · intro x hx b hbb
    have gh := hr (k*i+x) ((2*k-1)*j+b) (by omega) (by omega)
    simpa only [rowCount,Nat.add_assoc] using gh
  · intro b hbb
    simpa only [Nat.add_assoc] using hd (k*i) ((2*k-1)*j+b) E (by omega)
  · intro b hbb
    simpa only [Nat.add_assoc] using ha (k*i) ((2*k-1)*j+b) E (by omega)

/-- Tiling yields the full quantitative bound on every rectangle whose sides
are compatible with the block dimensions. -/
theorem tiled_grid_hole_bound {k : ℕ} [NeZero k] (h3 : 3 ∣ k) {s t : ℕ}
    {B : ℕ → ℕ → ℕ} (h : GridOK B k (k*s) ((2*k-1)*t)) :
    ((2*k-1)*2+1)*s*t ≤ boxCount B (k*s) ((2*k-1)*t) := by
  rw [box_tiles]
  have e : ((2*k-1)*2+1)*s*t =
      ∑ _j ∈ range t, ∑ _i ∈ range s, ((2*k-1)*2+1) := by
    simp
    ring
  rw [e]
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro i hi
  exact extra_hole_in_strip h3 (strip_from_tiles h (mem_range.mp hi) (mem_range.mp hj))

#print axioms tiled_grid_hole_bound


open Filter
open scoped Topology

noncomputable def occupiedFraction (B : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  1 - (boxCount B n n : ℝ)/(n:ℝ)^2

/-- Ku's finite maximum as a supremum of densities of admissible grids.
Maximizing over saturated configurations gives the same value: on a finite
board, any maximum configuration is saturated. -/
noncomputable def gridDensity (k n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ B, GridOK B k n n ∧ d = occupiedFraction B n }

private lemma all_holes (k w h : ℕ) (hk : 2 ≤ k) :
    GridOK (fun _ _ => 1) k w h := by
  refine ⟨fun _ _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    simpa [colCount] using hk
  · intro _ _ _ _
    simpa [rowCount] using hk
  · intro _ _ _ _
    simpa using hk
  · intro _ _ _ _
    simpa using hk

/-- Quantitative bound on a cofinal subsequence of the square boards. -/
theorem density_bound_on_multiples {k m : ℕ} [NeZero k] (h3 : 3 ∣ k) (hm : 0 < m) :
    gridDensity k (k*(2*k-1)*m) ≤ 1 - (2/(k:ℝ) + 1/((k:ℝ)*((2*k-1:ℕ):ℝ))) := by
  let w : ℕ := 2*k-1
  let n : ℕ := k*w*m
  change gridDensity k n ≤ 1 - (2/(k:ℝ) + 1/((k:ℝ)*(w:ℝ)))
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hw : 0 < w := by dsimp [w]; omega
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hk hw) hm
  have k2 : 2 ≤ k := by have := Nat.le_of_dvd hk h3; omega
  unfold gridDensity
  apply csSup_le
  · exact ⟨occupiedFraction (fun _ _ => 1) n, ⟨_,all_holes k n n k2,rfl⟩⟩
  · rintro d ⟨B,hB,rfl⟩
    have H := tiled_grid_hole_bound (B:=B) (s:=w*m) (t:=k*m) h3
      (by simpa only [w,n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hB)
    have H' : (w*2+1)*(w*m)*(k*m) ≤ boxCount B n n := by
      simpa only [w,n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
    have HH : (((w*2+1)*(w*m)*(k*m):ℕ):ℝ) ≤ (boxCount B n n : ℝ) := by
      exact_mod_cast H'
    unfold occupiedFraction
    apply sub_le_sub_left
    apply (le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)))).2
    have kr : (k:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
    have wr : (w:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw)
    calc
      (2/(k:ℝ) + 1/((k:ℝ)*(w:ℝ))) * (n:ℝ)^2 =
          (((w*2+1)*(w*m)*(k*m):ℕ):ℝ) := by
        dsimp only [n]
        push_cast
        field_simp
      _ ≤ _ := HH

/-- Ku Conjecture 5.1, with the exact gap of Corollary 3.9. The sole limit
hypothesis is the definition of the infinite-grid density (existence of this
limit is established in the source). No torus-to-grid transfer is assumed. -/
theorem ku_conjecture_5_1 {k : ℕ} [NeZero k] (h3 : 3 ∣ k) {D : ℝ}
    (hD : Tendsto (gridDensity k) atTop (𝓝 D)) :
    D ≤ 1 - 2/(k:ℝ) - 1/(2*(k:ℝ)^2-(k:ℝ)) ∧ D < 1 - 2/(k:ℝ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hw : 0 < 2*k-1 := by omega
  have hl : 0 < k*(2*k-1) := Nat.mul_pos hk hw
  have ht : Tendsto (fun m : ℕ => k*(2*k-1)*m) atTop atTop := by
    refine tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono ?_
    intro m hm
    exact hm.trans (by simpa using Nat.mul_le_mul_right m hl)
  have hb : D ≤ 1 - (2/(k:ℝ) + 1/((k:ℝ)*((2*k-1:ℕ):ℝ))) := by
    apply le_of_tendsto (hD.comp ht)
    exact (eventually_ge_atTop 1).mono (fun _ hm => density_bound_on_multiples h3 hm)
  have E : (k:ℝ)*((2*k-1:ℕ):ℝ) = 2*(k:ℝ)^2-(k:ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    ring
  have hp : 0 < 1/((k:ℝ)*((2*k-1:ℕ):ℝ)) :=
    one_div_pos.mpr (mul_pos (by exact_mod_cast hk) (by exact_mod_cast hw))
  constructor
  · rw [← E]
    linarith
  · linarith

#print axioms density_bound_on_multiples
#print axioms ku_conjecture_5_1

end KiwiLean.Wave20_8Grid
