import KiwiLean.S0047.EnlargedArmTransfer
import KiwiLean.S0047.NarrowFullFamily
import KiwiLean.S0047.SignedWideReserve

/-! A true arbitrary-height family on the actual enlarged source. The target
may extend far beyond the triangular degree. Uniform first-row slack strips
off both short arms, leaving only the checked narrow staircase family. -/
namespace KiwiLean.S0047.Shape
open OAI.Saxl
noncomputable section

def removeSingletons (μ:YoungDiagram) (k:ℕ) := colTruncate μ (μ.rowLen 0-k)

theorem restore_singletons {μ:YoungDiagram} {k:ℕ} (room:μ.rowLen 1+k≤μ.rowLen 0) :
    hAdd (removeSingletons μ k) (rect 1 k)=μ := by
  apply eq_of_rows;intro i
  rw [hAdd_row,removeSingletons,colTruncate_rowLen,rect_row]
  by_cases z:i=0
  · subst i;simp;omega
  · have H:=μ.rowLen_anti 1 i (by omega)
    rw [ite_eq_right (by omega:¬i<1)];omega

/-- All shapes with the displayed room reduce without any maximality or
regularity assumption beyond double support for their actual residual. -/
theorem enlarged_of_gap_residual {m b s:ℕ} (hm:4≤m) (hs:1≤s)
    (rp:0<2*b+s-1) (μ:YoungDiagram) (room:μ.rowLen 1+2*(2*b+s-1)≤μ.rowLen 0)
    (H:Both (staircase m) (removeSingletons μ (2*(2*b+s-1)))) :
    Both (enlarged m b s hm hs) μ :=by
  have B:=enlarged_padded_both hm hs rp H
  rwa [restore_singletons room] at B

/-- Entire, unconditional family: subtract 2r singleton columns; when the
unmodified remainder has width 2..m-1 and first-four sum ≤2m−1, both actual
Specht constituents exist on the real enlarged source. No bound on height,
and no conjectural general staircase theorem is assumed. -/
theorem enlarged_gap_narrow {m b s:ℕ} (hm:10≤m) (hs:1≤s) (rp:0<2*b+s-1)
    (μ:YoungDiagram) (deg:μ.card=(enlarged m b s (by omega) hs).card)
    (room:μ.rowLen 1+2*(2*b+s-1)≤μ.rowLen 0)
    (lo:2+2*(2*b+s-1)≤μ.rowLen 0)
    (hi:μ.rowLen 0≤m-1+2*(2*b+s-1))
    (top:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1+2*(2*b+s-1)) :
    Both (enlarged m b s (by omega) hs) μ := by
  let k:=2*(2*b+s-1)
  let τ:=removeSingletons μ k
  have eq:hAdd τ (rect 1 k)=μ:=restore_singletons room
  have sz:τ.card=(staircase m).card:=by
    have H:=congrArg YoungDiagram.card eq;rw [hAdd_card,rect_card,one_mul] at H
    rw [enlarged_card] at deg;dsimp [k] at H;omega
  let t:=canonicalTableau τ sz
  have r0:τ.rowLen 0=μ.rowLen 0-k:=by rw [show τ=colTruncate μ (μ.rowLen 0-k) from rfl,colTruncate_rowLen,Nat.min_eq_left (Nat.sub_le _ _)]
  have ri (i:ℕ) (h : 0 < i) : τ.rowLen i=μ.rowLen i:=by
    rw [show τ=colTruncate μ (μ.rowLen 0-k) from rfl,colTruncate_rowLen]
    have H:=μ.rowLen_anti 1 i (by omega);exact Nat.min_eq_right (by dsimp [k];omega)
  apply enlarged_of_gap_residual (by omega) hs rp μ room
  intro p
  have C:=NarrowGate.all_narrow_both hm τ t (by rw [r0];dsimp [k];omega)
    (by rw [r0];dsimp [k];omega) (by rw [r0,ri 1 (by decide),ri 2 (by decide),ri 3 (by decide)];dsimp [k];omega) p
  obtain ⟨f,h⟩:=C
  exact Occurs.from_one (stairTableau m) t (signedMultiplicity_of_cyclic t p f h)

#print axioms enlarged_gap_narrow
end
end KiwiLean.S0047.Shape
