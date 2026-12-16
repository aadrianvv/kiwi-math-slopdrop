import KiwiLean.R404.TriangularReservoirStripPeak

/-! The many strip trials for a forced-open rough reservoir can use
literal disjoint lattice strips separated by sixty small radii. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

def reservoirStripCount (l t : ℕ) : ℕ := l / (600*t)

def reservoirStripCenter {l t : ℕ} (j : Fin (reservoirStripCount l t)) : ℤ :=
  60*(t:ℤ)*(j.val:ℤ)

def reservoirStrip {l t : ℕ} (j : Fin (reservoirStripCount l t)) : Set Site :=
  {z | |z.1-reservoirStripCenter j| ≤ 20*(t:ℤ)}

theorem reservoirStrip_disjoint {l t : ℕ} (ht : 0 < t) :
    Pairwise (fun i j : Fin (reservoirStripCount l t) =>
      Disjoint (reservoirStrip i) (reservoirStrip j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have h : |reservoirStripCenter i-reservoirStripCenter j| ≤ 40*(t:ℤ) := by
    calc
      _ = |(reservoirStripCenter i-z.1)+(z.1-reservoirStripCenter j)| := by congr 1; ring
      _ ≤ |reservoirStripCenter i-z.1|+|z.1-reservoirStripCenter j| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_sub_comm (reservoirStripCenter i) z.1]
        linarith only [show |z.1-reservoirStripCenter i| ≤ _ from hi,
          show |z.1-reservoirStripCenter j| ≤ _ from hj]
  have hval : (i.val:ℤ) ≠ (j.val:ℤ) := by
    intro he
    exact hij (Fin.ext (by exact_mod_cast he))
  have hval' : (1:ℤ) ≤ |(i.val:ℤ)-(j.val:ℤ)| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hval))
  have ht' : 0 < (t:ℤ) := by exact_mod_cast ht
  have hh : 60*(t:ℤ) ≤ 60*(t:ℤ)*|(i.val:ℤ)-(j.val:ℤ)| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hval' (by positivity : 0 ≤ 60*(t:ℤ))
  have he : |reservoirStripCenter i-reservoirStripCenter j| =
      60*(t:ℤ)*|(i.val:ℤ)-(j.val:ℤ)| := by
    rw [reservoirStripCenter,reservoirStripCenter,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  omega

theorem reservoirStripCount_ge {l t : ℕ} (ht : 0 < t) (h : 1200*t ≤ l) :
    (l:ℝ)/(1200*(t:ℝ)) ≤ reservoirStripCount l t := by
  have hp : 0 < 600*t := by positivity
  have h₀ : (l:ℝ)/(600*(t:ℝ)) ≤ (reservoirStripCount l t:ℝ)+1 := by
    apply (div_le_iff₀ (by positivity : 0 < 600*(t:ℝ))).2
    have H := Nat.mod_lt l hp
    have H' := Nat.div_add_mod l (600*t)
    have HH : l ≤ (l/(600*t)+1)*(600*t) := by
      rw [Nat.add_mul,one_mul,mul_comm (l/(600*t))]
      omega
    exact_mod_cast HH
  have h2 : (2:ℝ) ≤ (l:ℝ)/(600*(t:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have H : (1200:ℝ)*t ≤ l := by exact_mod_cast h
    linarith
  have h3 : (l:ℝ)/(1200*(t:ℝ)) = ((l:ℝ)/(600*(t:ℝ)))/2 := by
    field_simp
    ring
  linarith

#print axioms reservoirStrip_disjoint
#print axioms reservoirStripCount_ge
end KiwiLean.R404.Triangular
