import KiwiLean.P5e.SpacedLimit
import KiwiLean.P5e.RangeMonitor
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose

/-! Every other occupied cell gives an ordered visit with a full-cell gap.
Rounding arbitrary square centers does not require selecting measurable times. -/
namespace KiwiLean.P5e.Visits
open Real MeasureTheory Finset Cooldown
noncomputable section

def InSquare (R : ℕ) (p x : Plane) :=
  |x.1-p.1| ≤ 1/(2*(R:ℝ)) ∧ |x.2-p.2| ≤ 1/(2*(R:ℝ))

def occupied (R : ℕ) (p : Plane) (X : ℝ → Plane) : Finset ℕ := by
  classical
  exact (range (R^2)).filter fun i ↦ ∃ t : ℝ, i/((R^2:ℕ):ℝ) ≤ t ∧
    t ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ) ∧ InSquare R p (X t)

def packed (R k : ℕ) (X : ℝ → Plane) := ∃ p : Plane, 2*k ≤ (occupied R p X).card

def lattice (m : ℕ) := axis m ×ˢ axis m
def locate (m : ℕ) (p : Plane) := (rounded m p.1,rounded m p.2)
def recover (m : ℕ) (w : ℤ × ℤ) := (decode m w.1,decode m w.2)

variable {m R k : ℕ} {p x : Plane} {X : ℝ → Plane}

theorem axis_cap (hm : 2 ≤ m) (hr : 0 < R) (hu : R ≤ m) {x p : ℝ}
    (hx : |x-p| ≤ 1/(2*(R:ℝ))) :
    |x - decode m (rounded m p)| ≤ 2/(3*(R:ℝ)) := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 6*(R:ℝ) ≤ (m:ℝ)^7 := by
    have hl := pow_le_pow_left₀ (by norm_num) hp 6
    rw [pow_succ]
    exact mul_le_mul (by linarith : 6 ≤ (m:ℝ)^6) (by exact_mod_cast hu)
      (by positivity) (by positivity)
  have he := round_error (show 0 < m by omega) p
  have hh := he.2.trans (one_div_le_one_div_of_le (by positivity) h₁)
  rw [show x-decode m (rounded m p) = (x-p)+(p-decode m (rounded m p)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hx
    ((abs_of_nonneg he.1).le.trans hh)).trans_eq ?_)
  field_simp
  ring

theorem rounded_inside (hm : 2 ≤ m) (hr : 0 < R) (hu : R ≤ m) (hx : InSquare R p x) :
    radial (x-recover m (locate m p)) < 1/((R^2:ℕ):ℝ) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (axis_cap hm hr hu hx.1) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (axis_cap hm hr hu hx.2) 2
  rw [sq_abs] at h₁ h₂
  refine (add_le_add h₁ h₂).trans_lt ?_
  rw [Nat.cast_pow]
  field_simp
  norm_num

theorem every_other (hr : 0 < R) (h : 2*k ≤ (occupied R p X).card) :
    ∃ t : ℕ → ℝ, (∀ j < k, 0 ≤ t j ∧ t j ≤ 1 ∧ InSquare R p (X (t j))) ∧
      ∀ j, j+1 < k → t j+1/((R^2:ℕ):ℝ) ≤ t (j+1) := by
  classical
  let f := (occupied R p X).orderEmbOfCardLe h
  let i (j : ℕ) := if hj : j < k then f ⟨2*j,by omega⟩ else 0
  have hi (j : ℕ) (hj : j < k) : i j < R^2 ∧
      ∃ t : ℝ, (i j:ℝ)/((R^2:ℕ):ℝ) ≤ t ∧ t ≤ ((i j:ℝ)+1)/((R^2:ℕ):ℝ) ∧
        InSquare R p (X t) := by
    have hh : i j ∈ occupied R p X := by
      simp only [i,dite_eq_left hj]
      exact orderEmbOfCardLe_mem _ _ _
    exact ⟨mem_range.mp (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  choose! t hl hu hw using (fun j hj ↦ (hi j hj).2)
  refine ⟨t,fun j hj ↦ ⟨(by positivity : 0 ≤ (i j:ℝ)/((R^2:ℕ):ℝ)).trans (hl j hj),
    (hu j hj).trans (div_le_one_of_le₀ ?_ (by positivity)),hw j hj⟩,?_⟩
  · exact_mod_cast Nat.succ_le_of_lt (hi j hj).1
  intro j hj
  have hg : i j + 2 ≤ i (j+1) := by
    simp only [i,dite_eq_left (show j < k by omega),dite_eq_left hj]
    let u : Fin (2*k) := ⟨2*j+1,by omega⟩
    have h₁ := f.strictMono (show (⟨2*j,by omega⟩ : Fin (2*k)) < u from
      Fin.mk_lt_mk.mpr (by omega))
    have h₂ := f.strictMono (show u < (⟨2*(j+1),by omega⟩ : Fin (2*k)) from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  refine (add_le_add (hu j (by omega)) le_rfl).trans (le_trans ?_ (hl (j+1) hj))
  rw [← add_div,add_assoc,show (1:ℝ)+1 = 2 by norm_num]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hg) (by positivity)

theorem bounded_center (hr : 0 < R) {d : ℕ} (h : ¬ Range.Escape ((d:ℝ)^2/2) X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : InSquare R p (X t)) :
    locate (d+1) p ∈ lattice (d+1) := by
  have hl : radial (X t) ≤ 2*((d:ℝ)^2/2) := not_lt.mp (fun hh ↦ h ⟨t,ht,ht',hh⟩)
  unfold radial at hl
  have hh : 1/(2*(R:ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith only [show (1:ℝ) ≤ R by exact_mod_cast hr]) (by positivity)
  have axisBound (x y p : ℝ) (hw : |x-p| ≤ 1/(2*(R:ℝ))) (hb : x^2+y^2 ≤ 2*((d:ℝ)^2/2)) :
      |p| ≤ ((d+1:ℕ):ℝ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hw.trans hh)
    rw [Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> nlinarith [sq_nonneg y,Nat.cast_nonneg (α := ℝ) d]
  exact mem_product.mpr ⟨round_mem (axisBound _ _ _ hx.1 hl),
    round_mem (axisBound _ _ _ hx.2 (by rw [add_comm]; exact hl))⟩

theorem packed_witness {d : ℕ} (hr : 0 < R) (hu : R ≤ d) (hk : 0 < k)
    (hp : packed R k X) (h : ¬ Range.Escape ((d:ℝ)^2/2) X) :
    ∃ w ∈ lattice (d+1), Windowed (R^2) k (recover (d+1) w) X := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨t,ht,hg⟩ := every_other hr hp
  obtain ⟨hl,hu',hx⟩ := ht 0 hk
  exact ⟨locate (d+1) p,bounded_center hr h hl hu' hx,t,fun j hj ↦
    ⟨(ht j hj).1,(ht j hj).2.1,rounded_inside (by omega) hr (by omega) (ht j hj).2.2⟩,hg⟩

#print axioms packed_witness
end
end KiwiLean.P5e.Visits