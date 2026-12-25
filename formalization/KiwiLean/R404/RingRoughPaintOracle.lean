import KiwiLean.R404.RingRoughMarkPixel
import KiwiLean.R404.Dec25CorridorRootPaintReads

/-! Any raster whose domain and ports are constant on each paint
admits a single fixed unpainted matrix for all masks. Entries probing
a terminal's own paint contact are removed by the pruned oracle. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set RimRead
open scoped Classical

structure FixedPaint {k : ℕ} (f : Fin k → Site) (r : ℕ) (D P Q : Set Site)
    (live left right : Fin k → Prop) : Prop where
  pos : 1 ≤ r
  apart : Pairwise fun i j => 2*r+1 < latticeDist (f i) (f j)
  state : ∀ i, ∀ x ∈ boxAround (f i) r,
    (x ∈ D ↔ live i) ∧ (x ∈ P ↔ left i) ∧ (x ∈ Q ↔ right i)

def contact {k : ℕ} (live left right : Fin k → Prop) (j : Bank k) (i : Fin k) : Prop :=
  live i ∧ match j with
  | .inl false => left i
  | .inl true => right i
  | .inr a => a = i

variable {k r : ℕ} {f : Fin k → Site} {D P Q : Set Site} {live left right : Fin k → Prop}

theorem FixedPaint.connected (fixed : FixedPaint f r D P Q live left right) (i : Fin k) :
    ∀ x ∈ patch f r D i, ∀ y ∈ patch f r D i, Walk (patch f r D i) x y := by
  intro x hx y hy
  have on := (fixed.state i x hx.2).1.mp hx.1
  refine (walk_boxAround hx.2 hy.2).mono ?_
  intro z hz
  exact ⟨(fixed.state i z hz).1.mpr on,hz⟩

theorem FixedPaint.contacts (fixed : FixedPaint f r D P Q live left right) :
    (fun j i => (paintBank (patch f r D) P Q j ∩ patch f r D i).Nonempty) =
      contact live left right := by
  funext j i
  apply propext
  have center : f i ∈ boxAround (f i) r := by simp [boxAround,latticeDist_self]
  constructor
  · rintro ⟨x,hx,hit⟩
    have cls := fixed.state i x hit.2
    refine ⟨cls.1.mp hit.1,?_⟩
    rcases j with ⟨_ | _⟩ | a
    · exact cls.2.1.mp hx
    · exact cls.2.2.mp hx
    exact by_contra fun ne => disjoint_left.mp (patch_apart fixed.apart D (Ne.symm ne)) hit hx
  rintro ⟨on,yes⟩
  have cls := fixed.state i (f i) center
  refine ⟨f i,?_,cls.1.mpr on,center⟩
  rcases j with ⟨_ | _⟩ | a
  · exact cls.2.1.mpr yes
  · exact cls.2.2.mpr yes
  change a = i at yes
  subst a
  have one : f i+(1,0) ∈ boxAround (f i) r := by
    change latticeDist (f i) (f i+(1,0)) ≤ r
    rw [GPSLocal.origin_dist_moved]
    exact fixed.pos
  exact ⟨_,⟨(fixed.state i _ one).1.mpr on,one⟩,Or.inl ⟨by simp,by simp⟩⟩

def paintSignal (f : Fin k → Site) (r : ℕ) (D P Q : Set Site)
    (inc : Bank k → Fin k → Prop) (pair : Bank k × Bank k) : Set Config :=
  let B := paintBank (patch f r D) P Q
  {ω | rootQuery inc pair.1 pair.2 ∧ across (exterior f r D true ω) (B pair.1) (B pair.2)}

def paintAnswer (σ : Fin k → Bool) (inc : Bank k → Fin k → Prop)
    (bits : Bank k × Bank k → Bool) :=
  oracle Sum.inr inc (fun a b => bits (a,b)) (chosenIndices σ true) (.inl false) (.inl true)

theorem FixedPaint.exact (fixed : FixedPaint f r D P Q live left right)
    (σ : Fin k → Bool) (ω : Config) :
    across {x | x ∈ D ∧ taggedPaint f r σ ω x = true} P Q ↔
      paintAnswer σ (contact live left right)
        (fun pair => decide (ω ∈ paintSignal f r D P Q (contact live left right) pair)) := by
  rw [tagged_filled fixed.apart]
  have read := root_pruned_oracle (patch f r D) P Q (exterior f r D true ω)
    fixed.connected (chosenIndices σ true) ((Finset.nodup_toList _).filter _)
  dsimp only at read
  rw [fixed.contacts] at read
  simp only [paintAnswer,decide_eq_true_eq]
  exact read

#print axioms FixedPaint.exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
