import KiwiLean.R404.RingRoughFilledTuple

/-! Terminals for the unpainted exterior gate tests, translated back
into the original configuration. The second terminal is the only one
that may extend to the outer rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Clock GPSLocal GPSLocal.Splice GPSMarks
open Nolin Nolin.Gates ArmMenger Fan Fill RimRead
open scoped Classical

def firstBank {l : ℕ} (r : ℕ) (idx : GateIndex l) : Set Site :=
  match idx.2 with
  | .inl i => gate r (rowPoint l r i)
  | .inr (.inl j) => gate r (rowPoint (2*l) r j)
  | .inr (.inr (i,_)) => gate r (rowPoint l r i)

def nextBank {l : ℕ} (r s t : ℕ) (idx : GateIndex l) : Set Site :=
  match idx.2 with
  | .inl _ => rim (s+1)
  | .inr (.inl _) => rim t
  | .inr (.inr (_,j)) => gate r (rowPoint (2*l) r j)

def translated (c : Site) (P : Set Site) := (fun z => c+z) '' P

def window (s t : ℕ) (c : Site) := boxAround c t \ boxAround c s

theorem gate_query_link {l : ℕ} (r s t : ℕ) (u : Config) (idx : GateIndex l) :
    gateQuery l r s t u idx ↔ link s t u idx.1 (firstBank r idx) (nextBank r s t idx) := by
  rcases idx with ⟨_,i | j | ⟨i,j⟩⟩ <;> rfl

theorem gate_bank_radius {l r h s t : ℕ} (scale : Scales l r h s t)
    (idx : GateIndex l) {x : Site} (hx : x ∈ firstBank r idx ∪ nextBank r s t idx) :
    latticeDist 0 x ≤ 2*l*r+h ∨ latticeDist 0 x = t := by
  have bound {n} (eq : n = l ∨ n = 2*l) (i : Fin (8*n)) (hit : x ∈ gate r (rowPoint n r i)) :
      latticeDist 0 x ≤ 2*l*r+h := by
    have low := upper hit
    rw [row_dist (row_mem.mpr ⟨i,rfl⟩)] at low
    have sm := scale.fine
    rcases eq with rfl | rfl
    · rw [mul_assoc]; omega
    omega
  rcases idx with ⟨b,i | j | ⟨i,j⟩⟩
  · rcases hx with p | q
    · exact .inl (bound (.inl rfl) i p)
    have low := scale.low
    change latticeDist 0 x = s+1 at q
    rw [mul_assoc]
    exact .inl (by omega)
  · rcases hx with p | q
    · exact .inl (bound (.inr rfl) j p)
    exact .inr q
  exact Or.inl (hx.elim (bound (.inl rfl) i) (bound (.inr rfl) j))

theorem lifted_link (c : Site) (s t : ℕ) (u : Config) (b : Bool) (P Q : Set Site) :
    link s t (shiftConfig c u) b P Q ↔
      across {x | x ∈ window s t c ∧ u x = b} (translated c P) (translated c Q) := by
  let S := {x | x ∈ window s t c ∧ u x = b}
  have eq : (fun z : Site => c+z) ⁻¹' S = shellSites s t (shiftConfig c u) b := by
    ext z
    change ((latticeDist c (c+z) ≤ t ∧ ¬ latticeDist c (c+z) ≤ s) ∧ u (c+z) = b) ↔
      ((latticeDist 0 z ≤ t ∧ z ≠ 0 ∧ u (c+z) = b) ∧ ¬ latticeDist 0 z ≤ s)
    rw [origin_dist_moved]
    have nz (h : ¬ latticeDist 0 z ≤ s) : z ≠ 0 := by
      rintro rfl; exact h (by simp [latticeDist_self])
    exact ⟨fun h => ⟨⟨h.1.1,nz h.1.2,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩⟩
  have walk (x y : Site) : Walk S (c+x) (c+y) ↔ Walk (shellSites s t (shiftConfig c u) b) x y := by
    rw [shifted_walk S c,eq,neg_add_cancel_left,neg_add_cancel_left]
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(walk _ _).mpr path⟩
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,path⟩
  exact ⟨x,hx,y,hy,(walk _ _).mp path⟩

#print axioms gate_bank_radius
#print axioms lifted_link
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
