import KiwiLean.ClumsyPacking.AuditA4Plane

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k N : ℕ} [NeZero N]
variable (C : ι → Shape k) (P : Set (ι×Point))

omit [Nonempty ι] [NeZero N] in
theorem covered_core_in_plane (hP : infiniteMaximal C P)
    (F : Finset (ι×Torus N))
    (hIncl : retained (k:=k) P N ⊆ F)
    (hPack : isPacking (fun i => reducedCells N (C i)) F)
    {x : Point} (hx : x∈square (4*(k:ℤ)) N)
    (hCov : reducePoint N x∈F.biUnion (translateTile (fun i => reducedCells N (C i)))) :
    x∈occupiedSquare C P N := by
  classical
  let S := fun i => reducedCells N (C i)
  obtain ⟨a,haF,ha⟩ := Finset.mem_biUnion.mp hCov
  obtain ⟨u,hu,HE⟩ := Finset.mem_map.mp ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  let w := x-p
  have hpB : InBox (k:ℤ) p := by
    have H := shape_inBox (C a.1) ⟨p,hp⟩
    exact ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩
  have hw : w∈square (3*(k:ℤ)) N :=
    square_sub (by simpa only [show 3*(k:ℤ)+(k:ℤ)=4*(k:ℤ) by ring] using hx) hpB
  have hA : reducePoint N w=a.2 := by
    change a.2+reducePoint N p=reducePoint N x at HE
    rw [map_sub]
    exact sub_eq_of_eq_add HE.symm
  obtain ⟨b,hb,hHit⟩ := torus_blocked_interior C P hP a.1 hw
  rw [hA] at hHit
  have hba : b=a := by
    by_contra hn
    exact (hit_iff_not_disjoint S b a).mp hHit (hPack b (hIncl hb) a haF hn)
  have haR : a∈retained (k:=k) P N := hba ▸ hb
  obtain ⟨a',ha',he⟩ := Finset.mem_image.mp haR
  obtain ⟨haSq,haP⟩ := (mem_interiorTiles (k:=k) P).mp ha'
  have haMem : reducePoint N x ∈ translateTile S a := Finset.mem_map.mpr
    ⟨reducePoint N p,Finset.mem_image_of_mem _ hp,HE⟩
  rw [←he] at haMem
  obtain ⟨y,hy,hyEq⟩ := (mem_tile_reduced C).mp haMem
  have hx0 := square_lower_margin (show (0:ℤ)≤4*(k:ℤ) by positivity) N hx
  have heq : y=x := reduce_square_injOn (planeTile_in_square C haSq hy) hx0 hyEq
  exact Finset.mem_filter.mpr ⟨hx0,a',haP,heq ▸ hy⟩

theorem finite_square_comparison (hP : infinitePacking C P) (hM : infiniteMaximal C P)
    (hk : 0<k) (hN : 8*(k:ℤ)+4<(N:ℤ)) :
    1 ≤ ((occupiedSquare C P N).card + 16*k*N : ℝ) / (N:ℝ)^2 * capacityRate k := by
  classical
  let S := fun i => reducedCells N (C i)
  obtain ⟨F,hInc,hF,hMax⟩ := maximal_extension S
    (fun i => Finset.image_nonempty.mpr ⟨0,(C i).has_origin⟩)
    (retained_packing (N:=N) C P hP)
  let T := F.biUnion (translateTile S)
  let B := square 0 N \ square (4*(k:ℤ)) N
  have Hsub : T ⊆ (occupiedSquare C P N ∪ B).image (reducePoint N) := by
    intro z hz
    let x := representatives z
    have hx0 : x ∈ square 0 N := representatives_mem z
    have Hred : reducePoint N x = z := reduce_representatives z
    refine Finset.mem_image.mpr ⟨x,?_ ,Hred⟩
    by_cases h : x∈square (4*(k:ℤ)) N
    · exact Finset.mem_union.mpr (Or.inl (covered_core_in_plane C P hM F hInc hF h (Hred.symm ▸ hz)))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx0,h⟩))
  have HT : T.card≤(occupiedSquare C P N).card+B.card := by
    exact (Finset.card_le_card Hsub).trans (Finset.card_image_le.trans (Finset.card_union_le ..))
  have HB : B.card≤16*k*N := by
    have HS : square (4*(k:ℤ)) N ⊆ square 0 N := square_lower_margin (by positivity) _
    have HE : (square (4*(k:ℤ)) N).card=(N-8*k)^2 := by
      rw [square_card]
      congr 1
      omega
    change (square 0 N \ square (4*(k:ℤ)) N).card≤_
    rw [Finset.card_sdiff_of_subset HS,square_card,HE]
    simp only [mul_zero,sub_zero,Int.toNat_natCast]
    have Hk : 8*k≤N := by omega
    have H₂ := Nat.sub_add_cancel Hk
    have H₃ : N^2≤(N-8*k)^2+16*k*N := by nlinarith
    omega
  have Hrate : 0≤capacityRate k := by
    unfold capacityRate
    split_ifs with h
    · unfold evenRate
      have H := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show (1:ℝ)≤k by exact_mod_cast hk)
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    · unfold oddRate
      have H := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (show (1:ℝ)≤2*k by
          have H : (1:ℝ)≤k := by exact_mod_cast hk
          linarith)
      linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h := torus_density_lower C F hk hN hF hMax
  have Hcard : (Fintype.card (Torus N):ℝ)=(N:ℝ)^2 := by simp [Torus,pow_two]
  rw [Hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast HT.trans (Nat.add_le_add_left HB _)) (by positivity)) Hrate)

#print axioms finite_square_comparison
end KiwiLean.AuditA4
