module

public import KiwiLean.R420.Induced
public import KiwiLean.R420.OddGap
public import KiwiLean.R420.FaceSum
public import KiwiLean.R420.Boundary

public section

/-! # Excluding a crease by passing to its zero section -/

noncomputable section
namespace KiwiLean.R420.Section
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {d e k : ℕ}
    {B : Submodule ℝ (V → ℝ)} {Δ : Complex V} {θ : Fin d → V → ℝ}
    {h : V → ℝ} {ι : W ↪ V} {φ : Fin e → W → ℝ}

local notation "A" => Canonical.Ring Δ θ
local notation "P" => Canonical.project Δ θ
local notation "U" => linear Δ θ
local notation "X" => vertex Δ θ
local notation "D" => induced Δ ι

omit [Fintype V] in
theorem not_base (G : PolyGraph B (adjacent Δ)) (sep : Separates (adjacent Δ) h) :
    (fun i => max (h i) 0) ∉ B := by
  intro mem
  obtain ⟨v,hv⟩ := sep.pos
  obtain ⟨w,hw⟩ := sep.neg
  have eq := G.star w _ mem fun i hi =>
    max_eq_right (not_lt.mp fun lt => sep.noCross _ _ lt hw (G.symm _ _ hi))
  exact hv.ne' ((max_eq_left hv.le).symm.trans (congrFun eq v))

omit [DecidableEq V] in
theorem form_linear (a : V → ℝ) : P (form a) ∈ U := by
  rw [form,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem nonedge (i j : V) (ne : ¬ adjacent Δ i j) :
    X i * X j = 0 := by
  have diff : i ≠ j := by
    rintro rfl
    apply ne
    simpa [adjacent] using Δ.vertex i
  have z : square Δ θ {i,j} = 0 := nonface_zero ne
  simpa only [square,Finset.prod_pair diff] using z

private theorem off (sep : Separates (adjacent Δ) h) (hh : h ∈ Submodule.span ℝ (Set.range θ))
    (i : V) (hi : h i ≠ 0) : X i * P (form fun j => max (h j) 0) = 0 := by
  rcases lt_or_gt_of_ne hi with hn | hp
  · rw [form,map_sum,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,mul_smul_comm]
    by_cases hj : 0 < h j
    · change max (h j) 0 • (X i * X j) = 0
      rw [nonedge (Δ:=Δ) i j (fun a => sep.noCross _ _ hj hn (by
        unfold adjacent at *
        rwa [Finset.pair_comm])),smul_zero]
    rw [max_eq_right (not_lt.mp hj),zero_smul]
  have z : P (form h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((form_mem_iff _).mpr hh)
  suffices X i * P (form fun j => max (h j) 0) = X i * P (form h) by
    rwa [z,mul_zero] at this
  rw [form,form,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,mul_smul_comm,mul_smul_comm]
  by_cases hj : h j < 0
  · change max (h j) 0 • (X i * X j) = h j • (X i * X j)
    rw [nonedge _ _ (sep.noCross _ _ hp hj),smul_zero,smul_zero]
  rw [max_eq_left (not_lt.mp hj)]

theorem exclude (G : PolyGraph B (adjacent Δ)) (base : Submodule.span ℝ (Set.range θ) ≤ B)
    (sep : Separates (adjacent Δ) h) (hh : h ∈ Submodule.span ℝ (Set.range θ))
    (zero : ∀ i, i ∈ Set.range ι ↔ h i = 0)
    (m : Rows ι θ φ) (interp : Interpolates Δ θ) (interp' : Interpolates D φ)
    (cut : Bounded Δ (k+3)) (hd : d = k+2+(k+2)) (he : e+1 = d)
    {tr : A →ₗ[ℝ] ℝ} {τ : Canonical.Ring D φ →ₗ[ℝ] ℝ}
    (soc : Socle U d tr) (top : Socle (linear D φ) e τ)
    {l : A} (hl : l ∈ U) (reg : Regular (U ^ (k+1)) (l^2))
    (links : Natural.Links Δ θ k l) :
    ¬ Invisible U (k+1) l (P (form fun j => max (h j) 0)) := by
  intro inv
  have soc := Eq.mp (congrArg (fun n => Socle U n tr) he.symm) soc
  let _ := Canonical.finite interp
  let x := P (form fun j => max (h j) 0)
  have ne : x ≠ 0 := by
    intro eq
    exact not_base G sep (base ((form_mem_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)))
  have ann (i : V) (hi : i ∉ Set.range ι) : X i * x = 0 :=
    off sep hh i (fun eq => hi ((zero _).mpr eq))
  have s := m.slice Δ ann (form_linear _) ne
  apply gap interp' top (k:=k) (by omega) (bounded ι cut)
    (b:=m.restrictRing Δ l) (by rw [← m.onto Δ]; exact ⟨_,hl,rfl⟩)
    (s.regular soc top (by omega) reg)
  apply s.all soc top (by omega) hl inv
  rintro b hb ⟨a,eq⟩ t ht
  apply m.annihilate Δ _ t ht
  intro i hi
  apply links i _ hb
  rw [mul_left_comm,eq,← mul_assoc,ann _ hi,zero_mul]

#print axioms exclude
end KiwiLean.R420.Section
