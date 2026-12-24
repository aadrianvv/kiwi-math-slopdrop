import KiwiLean.R404.Dec24ShapeCappedAtom

/-! K1613 equation (4): an absolute tail mass and a first-difference
bound control the pointwise values of a signed shell coefficient. The
finite interpolation window is chosen without any monotonicity of u. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Finset

theorem signed_tail_atom {u : ℕ → ℝ} {G B : ℝ} (g : 0<G) (n : ℕ)
    (grad : ∀ j ≥ n, |u (j+1)-u j| ≤ G)
    (tail : ∀ M : ℕ, ∑ j ∈ range (M+1), |u (n+j)| ≤ B) :
    |u n| ≤ Real.sqrt (4*G*B) := by
  let M := ⌈|u n|/(2*G)⌉₊
  have hM : |u n|/(2*G) ≤ (M:ℝ) := Nat.le_ceil _
  have room : |u n| ≤ 2*G*M := by
    have h := (div_le_iff₀ (show 0<2*G by positivity)).mp hM
    linarith
  have grad' (k : ℕ) (_hk : k<M) : abs (|u (n+k+1)|-|u (n+k)|)≤G :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (grad (n+k) (Nat.le_add_right n k))
  have sq := capped_atom_square (u := fun j => |u j|) (fun j => abs_nonneg _) g n M
    (fun k hk => grad' k hk) room (tail M)
  simpa only [Real.sqrt_sq (abs_nonneg (u n))] using Real.sqrt_le_sqrt sq

#print axioms signed_tail_atom
end KiwiLean.R404.Shape
end
