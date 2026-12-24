import KiwiLean.R404.PivotalOrder

/-! # A pair of physical separators splits both angular gaps

The order of two pairs on the lattice rim can be read in the chart
without choosing the orientation of the boundary parametrization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Contact
open Set Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel Nolin Nolin.Gates

variable {R : ℕ} {D : Pointed (boxAround 0 R)} {x y u v : Contact D}

theorem interlace_order (rp : 2 ≤ R) (xy : x.angle < y.angle) (uv : u.angle < v.angle)
    (a : x.angle ≠ u.angle) (b : x.angle ≠ v.angle)
    (c : y.angle ≠ u.angle) (d : y.angle ≠ v.angle)
    (p : x.key ≠ y.key) (q : u.key ≠ v.key)
    (xu : x.key ≠ u.key) (xv : x.key ≠ v.key) (yu : y.key ≠ u.key) (yv : y.key ≠ v.key)
    (alternate : interlace x.key u.key y.key v.key) :
    (x.angle < u.angle ∧ u.angle < y.angle ∧ y.angle < v.angle) ∨
    (u.angle < x.angle ∧ x.angle < v.angle ∧ v.angle < y.angle) := by
  unfold interlace at alternate
  rcases c.lt_or_gt with lo|hi
  · have bad := crossings rp xy lo uv p xv yu.symm q
    unfold interlace at bad
    omega
  rcases b.lt_or_gt with lt|gt
  case inr =>
    have bad := crossings rp uv gt xy q yu.symm xv p
    unfold interlace at bad
    omega
  rcases a.lt_or_gt with l|l <;> rcases d.lt_or_gt with r|r
  · exact Or.inl ⟨l,hi,r⟩
  · have bad := crossings rp l uv r xu p q.symm yv.symm
    unfold interlace at bad
    omega
  · have bad := crossings rp l xy r xu.symm q p.symm yv
    unfold interlace at bad
    omega
  exact Or.inr ⟨l,lt,r⟩

theorem separate_angles (rp : 2 ≤ R) (xy : x.angle < y.angle) (uv : u.angle ≠ v.angle)
    (a : x.angle ≠ u.angle) (b : x.angle ≠ v.angle)
    (c : y.angle ≠ u.angle) (d : y.angle ≠ v.angle)
    (p : x.key ≠ y.key) (q : u.key ≠ v.key)
    (xu : x.key ≠ u.key) (xv : x.key ≠ v.key) (yu : y.key ≠ u.key) (yv : y.key ≠ v.key)
    (alternate : interlace x.key u.key y.key v.key) :
    (x.angle < u.angle ∧ u.angle < y.angle ∨ x.angle < v.angle ∧ v.angle < y.angle) ∧
    ((u.angle < x.angle ∨ y.angle < u.angle) ∨ v.angle < x.angle ∨ y.angle < v.angle) := by
  rcases uv.lt_or_gt with l|l
  · rcases interlace_order rp xy l a b c d p q xu xv yu yv alternate with ⟨i,j,k⟩|⟨i,j,k⟩
    · exact ⟨Or.inl ⟨i,j⟩,Or.inr (Or.inr k)⟩
    exact ⟨Or.inr ⟨j,k⟩,Or.inl (Or.inl i)⟩
  have alt : interlace x.key v.key y.key u.key := fun eq => alternate eq.symm
  rcases interlace_order rp xy l b a d c p q.symm xv xu yv yu alt with ⟨i,j,k⟩|⟨i,j,k⟩
  · exact ⟨Or.inr ⟨i,j⟩,Or.inl (Or.inr k)⟩
  exact ⟨Or.inl ⟨j,k⟩,Or.inr (Or.inl i)⟩

#print axioms separate_angles
end KiwiLean.R404.Triangular.PivotalAngle.Contact
