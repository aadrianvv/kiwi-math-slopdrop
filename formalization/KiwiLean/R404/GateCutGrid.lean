import KiwiLean.R404.GateSeparation

/-! A mesh along the four sides of a lattice square. It covers the
whole boundary band, not just its extremal points. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger
open scoped Classical

def lines (R m n : ℕ) : Finset ℤ :=
  (Finset.range (161*n)).image (fun i : ℕ => (i:ℤ)*m - R)

def cutGrid (R m n : ℕ) : Finset Site :=
  (lines R m n).image (fun j => ((R:ℤ),j)) ∪
  (lines R m n).image (fun j => (-(R:ℤ),j)) ∪
  (lines R m n).image (fun j => (j,(R:ℤ))) ∪
  (lines R m n).image (fun j => (j,-(R:ℤ)))

theorem cutGrid_card (R m n : ℕ) : (cutGrid R m n).card ≤ 644*n := by
  have one (f : ℤ → Site) : ((lines R m n).image f).card ≤ 161*n :=
    Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have plus (A : Finset Site) (f : ℤ → Site) :
      (A ∪ (lines R m n).image f).card ≤ A.card + 161*n :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left (one f) _)
  unfold cutGrid
  apply (plus _ _).trans
  exact (Nat.add_le_add_right ((plus _ _).trans (Nat.add_le_add_right
    ((plus _ _).trans (Nat.add_le_add_right (one _) _)) _)) _).trans (by omega)

theorem cutGrid_far {R m n : ℕ} {z : Site} (h : z ∈ cutGrid R m n) :
    R ≤ latticeDist 0 z := by
  simp only [cutGrid, Finset.mem_union, Finset.mem_image] at h
  rcases h with ((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)|⟨j,_,rfl⟩ <;>
    simp [latticeDist,siteRadius]

private theorem lines_cover {R m n : ℕ} (size : 2*R ≤ 160*n*m)
    (mp : 0 < m) (np : 1 ≤ n) {x : ℤ} (hx : x.natAbs ≤ R+m) :
    ∃ j ∈ lines R m n, (x-j).natAbs ≤ m := by
  let k := (x+R).toNat
  have up : k ≤ 160*n*m + m := by unfold k; omega
  by_cases small : k ≤ 160*n*m
  · have le : k/m ≤ 160*n :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self k m).trans small) mp
    refine ⟨_,Finset.mem_image.mpr ⟨k/m,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    have low := Nat.div_mul_le_self k m
    have high : k < k/m*m + m := by
      have := Nat.mod_add_div k m
      rw [mul_comm m] at this
      have md := Nat.mod_lt k mp
      omega
    rw [← Nat.cast_mul]
    by_cases hn : x+(R:ℤ)<0
    · have eq : k = 0 := by unfold k; omega
      simp only [eq,Nat.zero_div,zero_mul,Nat.cast_zero]; omega
    have eq : (k:ℤ) = x+R := by unfold k; omega
    omega
  refine ⟨_,Finset.mem_image.mpr ⟨160*n,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [← Nat.cast_mul]
  have hi : x+(R:ℤ) = k := by unfold k at *; omega
  omega

theorem cutGrid_cover {R m n : ℕ} (size : 2*R ≤ 160*n*m)
    (mp : 0 < m) (np : 1 ≤ n) {x : Site}
    (inner : R ≤ latticeDist 0 x + m) (outer : latticeDist 0 x ≤ R+m) :
    ∃ z ∈ cutGrid R m n, latticeDist z x ≤ m := by
  simp only [latticeDist,sub_zero,siteRadius] at inner outer
  obtain ⟨i,hi,xi⟩ := lines_cover size mp np (show x.1.natAbs ≤ R+m by omega)
  obtain ⟨j,hj,xj⟩ := lines_cover size mp np (show x.2.natAbs ≤ R+m by omega)
  simp only [cutGrid,Finset.mem_union,Finset.mem_image]
  by_cases xp : R ≤ x.1 + (m:ℤ)
  · refine ⟨_,Or.inl (Or.inl (Or.inl ⟨j,hj,rfl⟩)),?_⟩
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]; omega
  by_cases xn : R ≤ -x.1 + (m:ℤ)
  · refine ⟨_,Or.inl (Or.inl (Or.inr ⟨j,hj,rfl⟩)),?_⟩
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]; omega
  by_cases yp : R ≤ x.2 + (m:ℤ)
  · refine ⟨_,Or.inl (Or.inr ⟨i,hi,rfl⟩),?_⟩
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]; omega
  refine ⟨_,Or.inr ⟨i,hi,rfl⟩,?_⟩
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]; omega

#print axioms cutGrid_cover
end KiwiLean.R404.Triangular.Nolin.Gates
