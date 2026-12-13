import Mathlib.Algebra.Order.Floor.Ring
import KiwiLean.R001.LatticeCoordinates
import KiwiLean.R001.RayIntervals
import KiwiLean.Wave3_7LatticePoly

/-! Counting a pyramid through its actual lattice slices over a normalized
base. Treat height zero separately, so both closed and half-open cuts have
the correct boundary conventions. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

variable {J : Type*}

def optionPoint {A : Type*} (h : A) (x : J → A) : Option J → A :=
  fun i ↦ i.elim h x

def embedBase (h : ℝ) (x : J → ℝ) : Option J → ℝ :=
  optionPoint h (h • x)

theorem mem_radial_lattice_slice {Q : Set (J → ℝ)} (h : ℝ) (hh : 0 < h) (T : Set ℝ)
    (k : ℕ) (hk : 0 < k) (z : Option J → ℤ) :
    z ∈ dilatedLattice k (radialPiece (embedBase h '' Q) T) ↔
      z=0 ∨ ∃ n : ℕ, 0 < n ∧ z none = n ∧
        ((n:ℝ)/((k:ℝ)*h)) ∈ T ∧ (fun j ↦ z (some j)) ∈ dilatedLattice n Q := by
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · intro hm
    change (k:ℝ)⁻¹ • castPoint z ∈ ({(0 : Option J → ℝ)} : Set (Option J → ℝ)) ∪ _ at hm
    rcases hm with he | ⟨t,ht,htp,y,⟨u,hu,rfl⟩,he⟩
    · left
      funext i
      have hh := congrFun (show (k:ℝ)⁻¹ • castPoint z = 0 from he) i
      change (k:ℝ)⁻¹ * (z i:ℝ) = 0 at hh
      have hz := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero K.ne')
      exact_mod_cast hz
    · have hcast : ((k:ℝ)*t) • embedBase h u = castPoint z := by
        rw [← smul_smul,he,smul_smul,mul_inv_cancel₀ K.ne',one_smul]
      have hheight : ((k:ℝ)*t)*h = (z none:ℝ) := congrFun hcast none
      have hpos : (0:ℤ) < z none := by
        exact_mod_cast (hheight ▸ mul_pos (mul_pos K htp) hh)
      let n := (z none).toNat
      have hn : (n:ℤ) = z none := Int.toNat_of_nonneg hpos.le
      have hn' : 0 < n := by omega
      have hN : 0 < (n:ℝ) := by exact_mod_cast hn'
      have hN' : (n:ℝ) = ((k:ℝ)*t)*h := by
        rw [← Int.cast_natCast,hn,← hheight]
      refine Or.inr ⟨n,hn',hn.symm,?_,?_⟩
      · have ht' : (n:ℝ)/((k:ℝ)*h) = t := by
          apply (div_eq_iff (mul_pos K hh).ne').mpr
          rw [hN']
          ring
        rwa [ht']
      · have hx : (n:ℝ)⁻¹ • castPoint (fun j ↦ z (some j)) = u := by
          funext j
          have hcoord : ((k:ℝ)*t)*(h*u j) = (z (some j):ℝ) := congrFun hcast (some j)
          change (n:ℝ)⁻¹*(z (some j):ℝ) = u j
          rw [← hcoord,show ((k:ℝ)*t)*(h*u j) = (n:ℝ)*u j by rw [hN']; ring,
            ← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]
        change (n:ℝ)⁻¹ • castPoint (fun j ↦ z (some j)) ∈ Q
        exact hx.symm ▸ hu
  · rintro (rfl | ⟨n,hn,hzn,ht,hx⟩)
    · apply Or.inl
      have h0 : castPoint (0 : Option J → ℤ) = 0 := by ext i; simp [castPoint]
      change (k:ℝ)⁻¹ • castPoint (0 : Option J → ℤ) = 0
      rw [h0,smul_zero]
    · have hN : 0 < (n:ℝ) := by exact_mod_cast hn
      let u := (n:ℝ)⁻¹ • castPoint (fun j ↦ z (some j))
      let t := (n:ℝ)/((k:ℝ)*h)
      change (k:ℝ)⁻¹ • castPoint z ∈ ({(0 : Option J → ℝ)} : Set (Option J → ℝ)) ∪ _
      refine Or.inr ⟨t,ht,div_pos hN (mul_pos K hh),embedBase h u,⟨u,hx,rfl⟩,?_⟩
      funext i
      have he : t*h = (k:ℝ)⁻¹*(n:ℝ) := by dsimp [t]; field_simp
      cases i with
      | none =>
        change t*h = (k:ℝ)⁻¹*(z none:ℝ)
        rw [hzn,Int.cast_natCast,he]
      | some j =>
        change t*(h*((n:ℝ)⁻¹*(z (some j):ℝ))) = (k:ℝ)⁻¹*(z (some j):ℝ)
        rw [← mul_assoc,← mul_assoc,he,mul_assoc (k:ℝ)⁻¹,
          mul_inv_cancel₀ hN.ne',mul_one]

/-- At each positive scale, extending an integral change of coordinates
gives a bijection of lattice points, even across differently labelled axes. -/
def normalizedLatticeEquiv {K : Type*} [Fintype J] [Fintype K]
    (e : (J → ℤ) ≃ₗ[ℤ] K → ℤ) (k : ℕ) (P : Set (J → ℝ)) :
    dilatedLattice k P ≃ dilatedLattice k (extendIntegralEquiv ℝ e '' P) := by
  let L := extendIntegralEquiv ℝ e
  apply e.toEquiv.subtypeEquiv
  intro z
  have eq : L ((k:ℝ)⁻¹ • castPoint z) = (k:ℝ)⁻¹ • castPoint (e z) := by
    rw [map_smul]
    exact congrArg (fun y : K → ℝ ↦ (k:ℝ)⁻¹ • y) (extendIntegralEquiv_int ℝ e z)
  change (k:ℝ)⁻¹ • castPoint z ∈ P ↔ (k:ℝ)⁻¹ • castPoint (e z) ∈ L '' P
  rw [← eq]
  exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨y,hy,he⟩ ↦ L.injective he ▸ hy⟩

section Counts
variable {J : Type*}

private def joinSlices (Q : Set (J → ℝ)) (H : Finset ℕ) :
    Option (Σ n : ↥H, dilatedLattice n.val Q) → Option J → ℤ
  | none => 0
  | some ⟨n,y⟩ => optionPoint (n.val:ℤ) y.val

/-- All lattice points of the radial piece are partitioned by their exact
integral heights. Height zero is the apex; positive heights have the same
integer coordinates as the corresponding dilation of the normalized base. -/
def radialSliceEquiv (Q : Set (J → ℝ)) (h : ℝ) (hh : 0 < h) (T : Set ℝ)
    (k : ℕ) (hk : 0 < k) (H : Finset ℕ)
    (hH : ∀ n : ℕ, n ∈ H ↔ 0 < n ∧ ((n:ℝ)/((k:ℝ)*h)) ∈ T) :
    Option (Σ n : ↥H, dilatedLattice n.val Q) ≃
      dilatedLattice k (radialPiece (embedBase h '' Q) T) := by
  let f (z : Option (Σ n : ↥H, dilatedLattice n.val Q)) :
      dilatedLattice k (radialPiece (embedBase h '' Q) T) := by
    refine ⟨joinSlices Q H z,(mem_radial_lattice_slice h hh T k hk _).mpr ?_⟩
    cases z with
    | none => exact Or.inl rfl
    | some w =>
      exact Or.inr ⟨w.1.val,((hH _).mp w.1.2).1,rfl,((hH _).mp w.1.2).2,w.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    have eq := congrArg Subtype.val he
    change joinSlices Q H x = joinSlices Q H y at eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        have hx := congrFun eq none
        change (0:ℤ) = y.1.val at hx
        have hpositive := ((hH _).mp y.1.2).1
        omega
    | some x =>
      cases y with
      | none =>
        have hx := congrFun eq none
        change ((x.1.val:ℕ):ℤ) = 0 at hx
        have hpositive := ((hH _).mp x.1.2).1
        omega
      | some y =>
        obtain ⟨n,x⟩ := x
        obtain ⟨m,y⟩ := y
        have hnm : n = m := by
          apply Subtype.ext
          have hh := congrFun eq none
          change (n.val:ℤ) = (m.val:ℤ) at hh
          exact_mod_cast hh
        subst m
        have hxy : x = y := Subtype.ext (funext fun j ↦ congrFun eq (some j))
        rw [hxy]
  · intro z
    rcases (mem_radial_lattice_slice h hh T k hk z.val).mp z.property with h0 | ⟨n,hn,he,ht,hq⟩
    · exact ⟨none,Subtype.ext h0.symm⟩
    · refine ⟨some ⟨⟨n,(hH n).mpr ⟨hn,ht⟩⟩,⟨_,hq⟩⟩,Subtype.ext ?_⟩
      funext i
      cases i with
      | none => exact he.symm
      | some j => rfl

theorem radial_slice_count (Q : Set (J → ℝ)) (h : ℝ) (hh : 0 < h) (T : Set ℝ)
    (k : ℕ) (hk : 0 < k) (H : Finset ℕ)
    (hH : ∀ n : ℕ, n ∈ H ↔ 0 < n ∧ ((n:ℝ)/((k:ℝ)*h)) ∈ T)
    (hfinite : ∀ n ∈ H, (dilatedLattice n Q).Finite) :
    (dilatedLattice k (radialPiece (embedBase h '' Q) T)).ncard =
      1 + ∑ n ∈ H, (dilatedLattice n Q).ncard := by
  classical
  let (n : ↥H) : Fintype (dilatedLattice n.val Q) := (hfinite _ n.property).fintype
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (radialSliceEquiv Q h hh T k hk H hH),
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma,add_comm]
  congr 1
  rw [← H.sum_attach]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

/-- A closed pyramid counts the normalized base at every positive integer
height through floor(k*h), plus the apex. -/
theorem closed_pyramid_count (Q : Set (J → ℝ)) (h : ℝ) (hh : 0 < h)
    (k : ℕ) (hk : 0 < k) (hfinite : ∀ n : ℕ, 0 < n → (dilatedLattice n Q).Finite) :
    (dilatedLattice k (radialPiece (embedBase h '' Q) (Icc 0 1))).ncard =
      1 + ∑ n ∈ Icc 1 (⌊(k:ℝ)*h⌋.toNat), (dilatedLattice n Q).ncard := by
  have K : 0 < (k:ℝ)*h := mul_pos (by exact_mod_cast hk) hh
  apply radial_slice_count Q h hh _ k hk _
  · intro n
    rw [Finset.mem_Icc]
    have hn0 : 0 ≤ ⌊(k:ℝ)*h⌋ := Int.floor_nonneg.mpr K.le
    have hU : n ≤ ⌊(k:ℝ)*h⌋.toNat ↔ (n:ℝ) ≤ (k:ℝ)*h := by
      rw [← Int.ofNat_le,Int.toNat_of_nonneg hn0,Int.le_floor,Int.cast_natCast]
    rw [hU]
    have hh := (div_le_iff₀ K : (n:ℝ)/((k:ℝ)*h) ≤ 1 ↔ _)
    rw [one_mul] at hh
    exact ⟨fun h ↦ ⟨by omega,div_nonneg (Nat.cast_nonneg _) K.le,hh.mpr h.2⟩,
      fun h ↦ ⟨by omega,hh.mp h.2.2⟩⟩
  · intro n hn
    exact hfinite n (Finset.mem_Icc.mp hn).1

/-- Removing the base changes the strict cutoff to ceil(k*h), excluded. -/
theorem open_base_pyramid_count (Q : Set (J → ℝ)) (h : ℝ) (hh : 0 < h)
    (k : ℕ) (hk : 0 < k) (hfinite : ∀ n : ℕ, 0 < n → (dilatedLattice n Q).Finite) :
    (dilatedLattice k (radialPiece (embedBase h '' Q) (Ico 0 1))).ncard =
      1 + ∑ n ∈ Ico 1 (⌈(k:ℝ)*h⌉.toNat), (dilatedLattice n Q).ncard := by
  have K : 0 < (k:ℝ)*h := mul_pos (by exact_mod_cast hk) hh
  apply radial_slice_count Q h hh _ k hk _
  · intro n
    rw [Finset.mem_Ico]
    have hn0 : 0 ≤ ⌈(k:ℝ)*h⌉ := Int.ceil_nonneg K.le
    have hU : n < ⌈(k:ℝ)*h⌉.toNat ↔ (n:ℝ) < (k:ℝ)*h := by
      rw [← Int.ofNat_lt,Int.toNat_of_nonneg hn0,Int.lt_ceil,Int.cast_natCast]
    rw [hU]
    have hh := (div_lt_iff₀ K : (n:ℝ)/((k:ℝ)*h) < 1 ↔ _)
    rw [one_mul] at hh
    exact ⟨fun h ↦ ⟨by omega,div_nonneg (Nat.cast_nonneg _) K.le,hh.mpr h.2⟩,
      fun h ↦ ⟨by omega,hh.mp h.2.2⟩⟩
  · intro n hn
    exact hfinite n (Finset.mem_Ico.mp hn).1

#print axioms closed_pyramid_count
#print axioms open_base_pyramid_count
end Counts

#print axioms mem_radial_lattice_slice
#print axioms normalizedLatticeEquiv
end
end KiwiLean.R001
