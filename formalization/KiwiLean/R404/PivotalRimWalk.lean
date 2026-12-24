import KiwiLean.R404.GateRimMetric
import KiwiLean.R404.TriangularReservoirAtoms

/-! # The two complementary intervals of a square rim

A pair of contacts does not separate two others if the two latter
keys are both inside the ordinary interval or both outside it. In
that case the two pairs have disjoint connecting walks on the rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Nolin Nolin.Gates
open scoped Classical

variable {R : ℕ} {x y u v : Site}

def arcRim (R : ℕ) (a b : ℤ) := {i | latticeDist 0 i = R ∧ rimKey R i ∈ Icc a b}
def outerRim (R : ℕ) (a b : ℤ) :=
  {i | latticeDist 0 i = R ∧ (rimKey R i ≤ a ∨ b ≤ rimKey R i)}

theorem wrap_rim (rp : 2 ≤ R) (hx : latticeDist 0 x = R) (hy : latticeDist 0 y = R) :
    Walk (outerRim R (rimKey R x) (rimKey R y)) x y := by
  let l := rimAt R 0
  let h := rimAt R (8*(R:ℤ)-1)
  have hl : latticeDist 0 l = R := by
    exact_mod_cast rimAt_dist (r := (R:ℤ)) (j := 0) le_rfl (by omega)
  have hh : latticeDist 0 h = R := by
    exact_mod_cast rimAt_dist (r := (R:ℤ)) (j := 8*(R:ℤ)-1) (by omega) (by omega)
  have kl : rimKey R l = 0 := key_rimAt le_rfl (by omega)
  have kh : rimKey R h = 8*(R:ℤ)-1 := key_rimAt (by omega) (by omega)
  have e : adjacent l h := by
    have le : l = (-(R:ℤ),-(R:ℤ)) := by
      unfold l rimAt
      rw [ite_eq_left (by omega)]
      simp
    have he : h = (-(R:ℤ),1-(R:ℤ)) := by
      unfold h rimAt
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      apply Prod.ext <;> dsimp only;omega
    rw [le,he]
    right;left
    constructor
    · rfl
    simp
  have a := (rim_walk rp hl hx (kl.trans_le (rim_bounds rp hx).1)).symm
  have b := (rim_walk rp hy hh (by rw [kh];have t := (rim_bounds rp hy).2;omega)).symm
  have f : Walk (outerRim R (rimKey R x) (rimKey R y)) x l :=
    by apply a.mono;exact fun _ hit => ⟨hit.1,Or.inl hit.2.2⟩
  have g : Walk (outerRim R (rimKey R x) (rimKey R y)) h y :=
    by apply b.mono;exact fun _ hit => ⟨hit.1,Or.inr hit.2.1⟩
  exact (f.tail e g.1).trans g

def Split (R : ℕ) (x y u v : Site) : Prop :=
  ∃ A B, A ⊆ boxAround 0 R ∧ B ⊆ boxAround 0 R ∧ Disjoint A B ∧ Walk A x y ∧ Walk B u v

theorem Split.flip (h : Split R x y u v) : Split R y x u v := by
  obtain ⟨A,B,a,b,d,p,q⟩ := h
  exact ⟨A,B,a,b,d,p.symm,q⟩

theorem Split.exchange (h : Split R x y u v) : Split R u v x y := by
  obtain ⟨A,B,a,b,d,p,q⟩ := h
  exact ⟨B,A,b,a,d.symm,q,p⟩

theorem split_ordered (rp : 2 ≤ R) (hx : latticeDist 0 x = R) (hy : latticeDist 0 y = R)
    (hu : latticeDist 0 u = R) (hv : latticeDist 0 v = R) (xy : rimKey R x ≤ rimKey R y)
    (uv : rimKey R u ≤ rimKey R v)
    (outside : rimKey R y < rimKey R u ∨ rimKey R v < rimKey R x ∨
      (rimKey R u < rimKey R x ∧ rimKey R y < rimKey R v) ∨
      (rimKey R x < rimKey R u ∧ rimKey R v < rimKey R y)) : Split R x y u v := by
  have sub (a b : ℤ) : arcRim R a b ⊆ boxAround 0 R := fun _ h => h.1.le
  have out (a b : ℤ) : outerRim R a b ⊆ boxAround 0 R := fun _ h => h.1.le
  have p := rim_walk rp hx hy xy
  have q := rim_walk rp hu hv uv
  rcases outside with l|r|⟨a,b⟩|⟨a,b⟩
  · exact ⟨_,_,sub _ _,sub _ _,Set.disjoint_left.mpr fun _ m n =>
      l.not_ge (n.2.1.trans m.2.2),p,q⟩
  · exact ⟨_,_,sub _ _,sub _ _,Set.disjoint_left.mpr fun _ m n =>
      r.not_ge (m.2.1.trans n.2.2),p,q⟩
  · refine ⟨_,_,sub _ _,out _ _,Set.disjoint_left.mpr ?_,p,wrap_rim rp hu hv⟩
    intro i m n
    exact n.2.elim (fun h => a.not_ge (m.2.1.trans h)) (fun h => b.not_ge (h.trans m.2.2))
  refine ⟨_,_,out _ _,sub _ _,Set.disjoint_left.mpr ?_,wrap_rim rp hx hy,q⟩
  intro i m n
  exact m.2.elim (fun h => a.not_ge (n.2.1.trans h)) (fun h => b.not_ge (h.trans n.2.2))

def interlace (a b c d : ℤ) : Prop :=
  ¬((a < b ∧ b < c ∨ c < b ∧ b < a) ↔ (a < d ∧ d < c ∨ c < d ∧ d < a))

theorem split_if_not_interlace (rp : 2 ≤ R) (hx : latticeDist 0 x = R)
    (hy : latticeDist 0 y = R) (hu : latticeDist 0 u = R) (hv : latticeDist 0 v = R)
    (a : rimKey R x ≠ rimKey R u) (b : rimKey R x ≠ rimKey R v)
    (c : rimKey R y ≠ rimKey R u) (d : rimKey R y ≠ rimKey R v)
    (no : ¬interlace (rimKey R x) (rimKey R u) (rimKey R y) (rimKey R v)) :
    Split R x y u v := by
  unfold interlace at no
  rcases le_total (rimKey R x) (rimKey R y) with l|l <;>
    rcases le_total (rimKey R u) (rimKey R v) with r|r
  · exact split_ordered rp hx hy hu hv l r (by omega)
  · exact (split_ordered rp hx hy hv hu l r (by omega)).exchange.flip.exchange
  · exact (split_ordered rp hy hx hu hv l r (by omega)).flip
  exact (split_ordered rp hy hx hv hu l r (by omega)).flip.exchange.flip.exchange

#print axioms split_if_not_interlace
end KiwiLean.R404.Triangular.PivotalAngle
