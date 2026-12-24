import KiwiLean.R404.FirstRimPrice
import KiwiLean.R404.GateRoutingPrice
import KiwiLean.R404.ExteriorArms

/-! A possible alternating interior fixes the order of the four contacts
on the outer cut. Only the walks between the two cuts need to be real
in the current percolation configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Switch Nolin.Gates Clock
open scoped Classical

structure Fan (R Q m l h : ℕ) (b : Bool) (u : Fin 4 → Site) (ω : Config) where
  ν : Config
  S : Seed Q l h b u ν
  trace : Fin 4 → Set Site
  sub : ∀ i, trace i ⊆ S.A.region i
  agree : ∀ i, EqOn ω ν (trace i)
  src : Fin 4 → Site
  rim : ∀ i, latticeDist 0 (src i) = R
  outside : ∀ i, trace i ⊆ insert (src i) (boxAround 0 R)ᶜ
  apart : ∀ i j, i ≠ j → ∀ x ∈ trace i, latticeDist 0 x ≤ R+m →
    ∀ y ∈ trace j, 2*m < latticeDist x y
  road : ∀ i, ∃ z ∈ boxAround (u i) h, Walk (trace i) (src i) z

def fan (R Q m l h : ℕ) (b : Bool) (u : Fin 4 → Site) :=
  {ω | Nonempty (Fan R Q m l h b u ω)}

variable {s R Q T m l r n a k h : ℕ} {u : Fin 4 → Site} {ω : Config} {b : Bool}

theorem fan_reads : ReadsColors (boxAround 0 Q) (fan R Q m l h b u) := by
  have move {ω η : Config} (e : EqOn ω η (boxAround 0 Q))
      (yes : ω ∈ fan R Q m l h b u) : η ∈ fan R Q m l h b u := by
    obtain ⟨F⟩ := yes
    exact ⟨{ F with agree := fun i =>
      (e.symm.mono ((F.sub i).trans (F.S.inside i))).trans (F.agree i) }⟩
  exact fun {_ _} e => ⟨move e,move e.symm⟩

private theorem safe_on_band {ν : Config} (M : Mesh R m r n) (sp : 1 ≤ s) (wide : 2*s ≤ R)
    (safe : ω ∉ unsafeCut R m r n) (eq : EqOn ω ν (boxAround 0 (s-1))ᶜ) :
    ν ∉ unsafeCut R m r n := by
  apply mt (unsafe_reads M ω ν ?_).mpr safe
  intro x hx
  have := hx.1
  exact eq (show ¬latticeDist 0 x ≤ s-1 by omega)

theorem fan_cover (M : Mesh R m r n) (L : Mesh Q l a k) (sp : 1 ≤ s)
    (wide : 2*s ≤ R) (gap : 2*R ≤ Q) (endpt : 2*Q ≤ T)
    {D : ℕ} (dp : 1 ≤ D) (big : D ≤ Q)
    (safe : ω ∉ unsafeCut R m r n) (free : ω ∉ unsafeCut Q l a k)
    (hit : ω ∈ possibleExterior s T) :
    ∃ j : Bool × (Fin 4 → ↥(cutGrid Q (Q/D) D)),
      ω ∈ fan R Q m l (Q/D) j.1 (fun i => (j.2 i).val) := by
  obtain ⟨ν,eq,A,inside⟩ := hit
  have hitR := safe_on_band M sp wide safe eq
  have hitQ := safe_on_band L sp (by omega) free eq
  have rp : 4 ≤ R := by have := M.mp; have := M.mr; have := M.rr; omega
  choose t far road using A.reaches
  have low (i : Fin 4) : latticeDist 0 (neighbor (A.direction i)) = 1 := by
    generalize A.direction i = x; fin_cases x <;> rfl
  have high (i : Fin 4) : latticeDist 0 (t i) = T := far i
  have slices (i : Fin 4) :
      Nonempty (Slice true Q (A.region i) (neighbor (A.direction i)) (t i)) :=
    sliced (road i) (by simp [firstSide,low]; omega) (by simp [firstSide,high]; omega)
  let P i := (slices i).some
  let B : Threads ν {x | latticeDist 0 x = Q} :=
    { A with
      region := fun i => (P i).region
      disjoint := fun {i j} e => (A.disjoint e).mono (P i).sub (P j).sub
      colored := fun i z hz => A.colored i z ((P i).sub hz)
      reaches := fun i => ⟨_,(P i).on_edge,(P i).walk⟩ }
  let h := Q/D
  have hp : 0 < h := Nat.div_pos big dp
  have scale : 2*Q ≤ 160*D*h := by
    have := Nat.mod_add_div Q D
    have left := Nat.mod_lt Q dp
    have right := Nat.le_mul_of_pos_right D hp
    rw [mul_assoc]; dsimp [h] at *; omega
  choose u grid mark using fun i => cutGrid_cover scale hp dp (x:=(P i).hit)
    (by rw [Slice.on_edge]; omega) (by rw [Slice.on_edge]; omega)
  have col (i : Fin 4) : ∀ z ∈ A.region i, ν z = parityColor A.first i := fun z hz => (A.colored i z hz).2
  let seed : Seed Q l h A.first u ν := by
    refine ⟨B,rfl,fun i => (P i).inside,?_,?_⟩
    · intro i j ne x hx near y hy
      have sm : latticeDist 0 x ≤ Q := (P i).inside hx
      exact (P i).separated (P j) (A.disjoint ne) (col i) (col j)
        (.inl (by rw [low]; omega)) (.inr (by rw [high]; omega)) (.inl (by rw [low]; omega))
        L hitQ hx near (by omega) hy
    intro i
    refine ⟨_,mark i,(P i).on_edge,(P i).walk.mono ?_⟩
    intro x hx
    refine ⟨hx,?_⟩
    rcases (P i).stopped hx with e|lo
    · exact .inl e
    exact .inr (show latticeDist 0 x ≤ Q-1 by have : latticeDist 0 x < Q := lo; omega)
  have inner (i : Fin 4) :
      Nonempty (Slice false R (P i).region (P i).hit (neighbor (A.direction i))) :=
    sliced (P i).walk.symm (by simp [firstSide,Slice.on_edge]; omega)
      (by simp [firstSide,low]; omega)
  let X i := (inner i).some
  refine ⟨⟨A.first,fun i => ⟨u i,grid i⟩⟩,⟨⟨ν,seed,fun i => (X i).region,fun i => (X i).sub,?_,
    fun i => (X i).hit,fun i => (X i).on_edge,?_,?_,fun i => ⟨_,mark i,(X i).walk.symm⟩⟩⟩⟩
  · intro i z hz
    have := (X i).outside z hz
    exact eq (show ¬latticeDist 0 z ≤ s-1 by omega)
  · intro i z hz
    rcases (X i).stopped hz with e|lo
    · exact .inl e
    exact .inr (not_le.mpr (show R < latticeDist 0 z from lo))
  intro i j ne x hx near y hy
  have sm := (X i).outside x hx
  exact (X i).separated (X j) (B.disjoint ne)
    (fun z hz => col i z ((P i).sub hz)) (fun z hz => col j z ((P j).sub hz))
    (.inr (by rw [Slice.on_edge]; omega)) (.inl (by rw [low]; omega))
    (.inr (by rw [Slice.on_edge]; omega)) M hitR hx (by omega) near hy

#print axioms fan_cover
end KiwiLean.R404.Triangular.Shore
