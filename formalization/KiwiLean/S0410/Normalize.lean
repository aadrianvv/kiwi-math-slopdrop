module

public import KiwiLean.S0410.Masks

@[expose] public section

namespace KiwiLean.S0410

theorem totalDegree_le_of_divides {n : ℕ} {a b : Fin n → ℕ} (h : Divides a b) :
    totalDegree a ≤ totalDegree b := by
  exact Finset.sum_le_sum (fun i _ => h i)

theorem eq_of_divides_of_totalDegree_eq {n d : ℕ} {a b : Fin n → ℕ}
    (h : Divides a b) (ha : totalDegree a = d) (hb : totalDegree b = d) : a = b := by
  funext i
  apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := a) (g := b)
    (fun j _ => h j)).mp ?_ i (Finset.mem_univ i)
  exact ha.trans hb.symm

theorem divisorProfile_self {n d : ℕ} (F : Finset (Fin n → ℕ))
    (h : ∀ a ∈ F, totalDegree a = d) : divisorProfile F d = F.card := by
  classical
    unfold divisorProfile
    symm
    apply Finset.card_bij (fun a ha => ⟨a, h a ha⟩)
    · intro a ha
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, a, ha, fun _ => le_rfl⟩
    · intro a ha b hb hab
      exact congrArg Subtype.val hab
    · intro b hb
      rw [Finset.mem_filter] at hb
      rcases hb.2 with ⟨a, ha, hdiv⟩
      have heq : a = b.val := (eq_of_divides_of_totalDegree_eq hdiv b.property (h a ha)).symm
      refine ⟨a, ha, ?_⟩
      exact Subtype.ext heq

namespace Triple

def trim (a : Triple) (r : ℕ) : Triple :=
  ⟨min a.x r, min a.y (r-min a.x r), r-min a.x r-min a.y (r-min a.x r)⟩

theorem trim_degree (a : Triple) (r : ℕ) : (trim a r).degree = r := by
  have hx₁ := Nat.min_le_left a.x r
  have hx₂ := Nat.min_le_right a.x r
  have hy₁ := Nat.min_le_left a.y (r-min a.x r)
  have hy₂ := Nat.min_le_right a.y (r-min a.x r)
  change min a.x r + min a.y (r-min a.x r) +
    (r-min a.x r-min a.y (r-min a.x r)) = r
  omega

theorem trim_leq (a : Triple) (r : ℕ) (h : r ≤ a.degree) : (trim a r).leq a = true := by
  have h' : min a.x r ≤ a.x ∧ min a.y (r-min a.x r) ≤ a.y ∧
      (r-min a.x r-min a.y (r-min a.x r)) ≤ a.z := by
    refine ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, ?_⟩
    have hx := Nat.min_le_left a.x r
    have hy := Nat.min_le_left a.y (r-min a.x r)
    unfold degree at h
    omega
  exact decide_eq_true h'

end Triple

theorem degree_eq_nine_of_mid {d : ℕ} {F : Finset (Fin 3 → ℕ)}
    (hF : F.Nonempty) (hdeg : ∀ a ∈ F, totalDegree a = d)
    (hprof : ∀ q, divisorProfile F q = midH q) : d = 9 := by
  classical
    have h9pos : 0 < divisorProfile F 9 := by rw [hprof 9]; decide
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h9pos
    rw [Finset.mem_filter] at hb
    rcases hb.2 with ⟨a, ha, hdiv⟩
    have hle := totalDegree_le_of_divides hdiv
    have hb9 : totalDegree b.val = 9 := b.property
    rw [hb9, hdeg a ha] at hle
    have hd9 : 9 ≤ d := hle
    have hdle : d ≤ 9 := by
      by_contra! hd
      have hd10 : 10 ≤ d := by omega
      obtain ⟨a, ha⟩ := hF
      let b := Triple.trim (Triple.ofFun a) 10
      have hbdeg : totalDegree b.toFun = 10 := by
        rw [Triple.toFun_degree]
        exact Triple.trim_degree _ _
      have hba : 10 ≤ (Triple.ofFun a).degree := by
        rw [Triple.ofFun_degree, hdeg a ha]
        exact hd10
      have hbdiv : Divides b.toFun a := by
        rw [← Triple.toFun_ofFun a]
        exact Triple.divides_toFun_iff.mpr (Triple.trim_leq _ _ hba)
      have hpos : 0 < divisorProfile F 10 :=
        Finset.card_pos.mpr ⟨⟨b.toFun, hbdeg⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hbdiv⟩⟩
      rw [hprof 10] at hpos
      have hzero : midH 10 = 0 := by decide
      rw [hzero] at hpos
      omega
    omega

theorem card_eq_four_of_mid {F : Finset (Fin 3 → ℕ)}
    (hdeg : ∀ a ∈ F, totalDegree a = 9)
    (hprof : ∀ q, divisorProfile F q = midH q) : F.card = 4 := by
  have h := divisorProfile_self F hdeg
  rw [hprof 9] at h
  have hmid : midH 9 = 4 := by decide
  rw [hmid] at h
  exact h.symm

end KiwiLean.S0410
