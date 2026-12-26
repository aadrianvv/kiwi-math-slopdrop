import KiwiLean.S0009.Cylinder

/-! Upper and lower tests on words. The upper test only asks for
one realization and the lower test is valid under every extension. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def MaxWord (n : ℕ) (u : ℝ) :=
  duration n ∩ {w | ∃ p, Matches w p ∧ p ∈ MaxHit n u}

def WinWord (n : ℕ) (x : ℝ) :=
  duration n ∩ {w | ∀ p, Matches w p → p ∈ Witness n x}

lemma Simple.max_words {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (m n : ℕ) (u : ℝ) :
    μ.real {p | shift p m ∈ MaxHit n u} ≤ fairCoin.law.real (MaxWord n u) := by
  let W := MaxWord n u
  have B : W ⊆ duration n := inter_subset_left
  rw [measureReal_def,measureReal_def,←S.cylinders_price m B]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [S.has_word m n] with p hp
  intro h
  obtain ⟨w,hw,q⟩ := hp
  exact mem_iUnion.mpr ⟨⟨w,hw,shift p m,q,h⟩,q⟩

lemma Simple.win_words {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (n : ℕ) (x : ℝ) : fairCoin.law.real (WinWord n x) ≤ μ.real (Witness n x) := by
  let W := WinWord n x
  have B : W ⊆ duration n := inter_subset_left
  rw [measureReal_def,measureReal_def,←S.cylinders_price 0 B]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono
  intro p h
  obtain ⟨w,q⟩ := mem_iUnion.mp h
  have E : shift p 0 = p := funext fun _ => by simp [shift]
  exact w.property.2 p (by rw [←E];exact q)

lemma word_crossing {n : ℕ} {u : ℝ} {w : Word} (h : w ∈ MaxWord n u)
    {k : ℕ} (kp : 0 < k) (p : ∀ z : ℤ, u ≤ z → (k:ℤ) ≤ z) :
    ∃ r ∈ pass k, ∃ t, r++t=w ∧ ∃ q, Matches w q ∧
      ∃ i ≤ n, r.length ≤ i ∧ ∃ z, (k:ℤ) ≤ z ∧ Favourite q i z := by
  obtain ⟨l,q,hw,i,hi,z,hz,g⟩ := h
  have K := p z hz
  obtain ⟨v,t,rfl,L⟩ := word_cut (w := w) (i := i) (hi.trans (show n ≤ w.length from
    (show w.length = n from l).symm.le))
  have V := favourite_used g
  have D : 0 < localCount v z := by
    rw [←L,hw.left.count_eq,ite_eq_right (by omega),add_zero] at V
    exact V
  obtain ⟨a,ha,b,rfl⟩ := tick_split (k := 1) (S := {z}) D
  obtain ⟨r,hr,c,rfl⟩ := crosses (w := a) (z := k)
    (Or.inl ⟨by omega,by rw [(tick_one.mp ha).2];exact K⟩)
  have E : r.length ≤ i := by rw [←L,List.length_append,List.length_append];omega
  exact ⟨r,hr,c++b++t,by simp,q,hw,i,hi,E,z,K,g⟩

lemma max_covered {n k : ℕ} {u : ℝ} (kp : 0 < k)
    (p : ∀ z : ℤ, u ≤ z → (k:ℤ) ≤ z) :
    MaxWord n u ⊆ join (pass k) univ := by
  intro w h
  obtain ⟨r,hr,t,e,_⟩ := word_crossing h kp p
  exact ⟨r,hr,t,mem_univ _,e⟩

end KiwiLean.S0009
