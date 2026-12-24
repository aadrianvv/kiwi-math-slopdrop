module

public import KiwiLean.R420.PrimitiveSignature
public import KiwiLean.R420.ParityCount

public section

/-! # Middle Hodge–Riemann from the lower degrees

The primitive subspaces of parity opposite to the middle contribute
orthogonal negative subspaces after multiplication by the appropriate
powers of the support class. Their dimensions already saturate the
facet count. A nonpositive primitive class in the middle degree would
exceed that count.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Origin Signature
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ} (S : Shell Δ d) (interp : Interpolates Δ θ)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (t : PositiveTrace Δ θ tr) (dim : m+m=d)
    {l : Canonical.Ring Δ θ} (hl : l ∈ linear Δ θ)
    (low : ∀ i r : ℕ, i < m → i+i+r=d → ∀ a ∈ linear Δ θ ^ i,
      l^(r+1)*a=0 → a ≠ 0 → 0 < (-1:ℝ)^i * tr (l^r * a * a))
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ

namespace Shell

variable [Fintype (Facet Δ d)]
include interp t dim hl low

private theorem negative_part (k : ℕ) (hk : k ≤ m) :
    ∃ E : Submodule ℝ A, E ≤ U ^ m ∧ Negative tr m E ∧
      (∀ a ∈ E, l^(m-k+1) ∣ a) ∧
      2*S.parityCount m k + (if (-1:ℝ)^k = (-1:ℝ)^m then 0 else S.prev k)
        ≤ (S.below k).card + finrank ℝ E := by
  let _ := Canonical.finite interp
  induction k with
  | zero =>
    refine ⟨⊥,bot_le,?_,?_,?_⟩
    · intro a ha ne; exact (ne ha).elim
    · intro a ha; rw [show a = 0 from ha]; exact dvd_zero _
    simp [parityCount,below,prev]
  | succ k ih =>
    obtain ⟨E,le,neg,dvd,size⟩ := ih (by omega)
    rw [S.parity_succ,S.below_succ,S.prev_succ]
    have div (a) (ha : a ∈ E) : l^(m-k) ∣ a :=
      dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (dvd a ha)
    rw [show m-(k+1)+1 = m-k by omega]
    by_cases same : (-1:ℝ)^k = (-1:ℝ)^m
    · have diff : (-1:ℝ)^(k+1) ≠ (-1:ℝ)^m := by
        rw [pow_succ,same]
        rcases neg_one_pow_eq_or ℝ m with h|h <;> rw [h] <;> norm_num
      refine ⟨E,le,neg,div,?_⟩
      rw [ite_eq_left same] at size
      rw [ite_eq_left same,ite_eq_right diff]
      omega
    have same' : (-1:ℝ)^(k+1) = (-1:ℝ)^m := by
      rw [pow_succ,mul_neg_one,flip same]
    obtain ⟨F,mem,good,pure,cnt⟩ := primitive hl (by omega : k ≤ m) same
      (low k (2*(m-k)) (by omega) (by omega))
    have orth (x) (hx : x ∈ E) (y) (hy : y ∈ F) : x*y = 0 := by
      obtain ⟨b,rfl⟩ := dvd x hx
      rw [mul_right_comm,(pure _ hy).2,zero_mul]
    refine ⟨E ⊔ F,sup_le le mem,neg.sup good orth,?_,?_⟩
    · intro a ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
      exact dvd_add (div _ hx) (pure _ hy).1
    rw [ite_eq_right same] at size
    rw [ite_eq_right same,ite_eq_left same',rank_sup neg orth]
    rw [← S.level_card interp t k,
      show m+m+1-k=d+1-k by omega,← S.prev_rank interp t (by omega)] at cnt
    omega

theorem middle (P : Samples Δ θ) (ordered : S.R = P.negative)
    {a : A} (ha : a ∈ U ^ m) (zero : l*a=0) (nz : a ≠ 0) :
    0 < (-1:ℝ)^m * tr (a*a) := by
  let _ := Canonical.finite interp
  obtain ⟨E,le,neg,dvd,size⟩ := S.negative_part interp t dim hl low m le_rfl
  rw [ite_eq_left rfl,add_zero] at size
  simp only [Nat.sub_self,zero_add,pow_one] at dvd
  by_contra! bad
  obtain ⟨T,sub,nonpos,rank⟩ := adjoin le neg dvd ha nz zero bad
  have bound := S.signature_bound P interp t dim ordered sub nonpos
  rw [S.opposite_count interp t dim,rank] at bound
  omega

end Shell

include t dim hl low in
theorem middle_hr (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
    {a : A} (ha : a ∈ U ^ m) (zero : l*a=0) (nz : a ≠ 0) :
    0 < (-1:ℝ)^m * tr (a*a) := by
  classical
  have r := Section.dim full
  have ip := Section.interpolate p z
  obtain ⟨P⟩ := Facet.samples ip r
  have back (s) (face : Δ.face s) : ∃ t : Facet Δ d, t.val \ P.negative t ⊆ s ∧ s ⊆ t.val := by
    obtain ⟨v,hv,sub⟩ := P.opposite.cover p z r face
    rw [P.flip] at hv
    exact ⟨v,hv,sub⟩
  let S : Shell Δ d := ⟨P.height,P.negative,P.sub,fun _ => P.cover p z r,back,P.high p z,P.low p z⟩
  exact S.middle ip t dim hl low P rfl ha zero nz

#print axioms middle_hr
end KiwiLean.R420
