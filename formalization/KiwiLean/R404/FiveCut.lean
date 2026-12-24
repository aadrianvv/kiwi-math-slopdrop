import KiwiLean.R404.FirstRimPrice
import KiwiLean.R404.FiveToggle

/-! The first inward stop for the unordered three-white two-black
event. The labels of the three white arms have not yet been ordered. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates
open Shore (Mesh unsafeCut Slice sliced corner_margin firstSide)
open scoped Classical

abbrev Ix := Fin 3 ⊕ Fin 2

def dye : Ix → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem balanced_dye (e : Fin 5 ≃ Ix) : balanced (dye ∘ e) := by
  let S := Finset.univ.filter (fun i : Ix => dye i = true)
  have size : S.card = 3 := by decide
  have eq : Finset.univ.filter (fun i => (dye ∘ e) i = true) = S.map e.symm.toEmbedding := by
    ext i
    simp [S]
  unfold balanced
  rw [eq,Finset.card_map,size]

variable {s R T m r n h : ℕ} {ω : Config} {u : Fin 5 → Site}

def labels : Fin 5 ≃ Ix := Fintype.equivOfCardEq (by simp [Ix])

structure Landed (R T h : ℕ) (u : Fin 5 → Site) (ω : Config) where
  region : Fin 5 → Set Site
  disjoint : Pairwise (Disjoint on region)
  pure : ∀ i, ∀ q ∈ region i, ω q = dye (labels i)
  range : ∀ i, ∀ q ∈ region i, R ≤ latticeDist 0 q ∧ latticeDist 0 q ≤ T
  touch : Fin 5 → Site
  edge : ∀ i, latticeDist 0 (touch i) = R
  mark : ∀ i, latticeDist (u i) (touch i) ≤ h
  spread : Pairwise (fun i j => 200*h < latticeDist (touch i) (touch j))
  clear : ∀ i, min (touch i).1.natAbs (touch i).2.natAbs + 200*h < R
  path : ∀ i, ∃ t, latticeDist 0 t = T ∧ Walk (region i) (touch i) t

def landed (R T h : ℕ) (u : Fin 5 → Site) := {ω | Nonempty (Landed R T h u ω)}

theorem first_land (M : Mesh R m r n) (start : 2*s ≤ R) (finish : 2*R ≤ T)
    (tiny : 100*h ≤ m) (hp : 1 ≤ h) {D : ℕ} (dp : 1 ≤ D) (size : 2*R ≤ 160*D*h)
    (safe : ω ∉ unsafeCut R m r n) (arms : ω ∈ phaseEvent 3 0 s T) :
    ∃ f : Fin 5 → ↥(cutGrid R h D), ω ∈ landed R T h (fun i => (f i).val) := by
  obtain ⟨A⟩ := arms
  have rp : 1 ≤ R := by have := M.mr; have := M.rr; omega
  have low (i : Ix) : 2*latticeDist 0 (A.source i) ≤ R :=
    (Nat.mul_le_mul_left _ (A.starts i)).trans start
  have high (i : Ix) : 2*R ≤ latticeDist 0 (A.target i) := (A.ends i).symm ▸ finish
  have col (i : Ix) : ∀ z ∈ A.region i, ω z = dye i := by
    intro z hz
    have := (A.colored i hz).1.1
    cases i <;> exact this
  have slices (i : Ix) : Nonempty (Slice false R (A.region i) (A.target i) (A.source i)) :=
    sliced (A.walk i).symm (by simp [firstSide]; have := high i; omega)
      (by simp [firstSide]; have := low i; omega)
  let P i := (slices i).some
  choose v grid mark using fun i : Fin 5 => cutGrid_cover size hp dp (x:=(P (labels i)).hit)
    (by rw [Slice.on_edge]; omega) (by rw [Slice.on_edge]; omega)
  refine ⟨fun i => ⟨v i,grid i⟩,⟨⟨fun i => (P (labels i)).region,
    fun i j ne => (A.disjoint (labels.injective.ne ne)).mono (P _).sub (P _).sub,
    fun i z hz => col _ _ ((P _).sub hz),
    fun i z hz => ⟨(P _).outside z hz,(A.colored _ ((P _).sub hz)).2⟩,
    fun i => (P (labels i)).hit,fun _ => Slice.on_edge _,mark,?_,?_,
    fun i => ⟨_,A.ends _,(P (labels i)).walk.symm⟩⟩⟩⟩
  · intro i j ne
    let p := P (labels i)
    let q := P (labels j)
    exact lt_of_le_of_lt (by omega : 200*h ≤ 2*m)
      (p.separated q (A.disjoint (labels.injective.ne ne)) (col _) (col _)
      (.inr (high _)) (.inl (low _)) (.inr (high _)) M safe p.walk.target_mem
      (by rw [Slice.on_edge]; omega) (by rw [Slice.on_edge]; omega) q.walk.target_mem)
  intro i
  let p := P (labels i)
  have no := corner_margin M safe (fun _ hz => col _ _ (p.sub hz)) (.inr (high _)) p.walk.symm
    (by rw [Slice.on_edge]; omega)
  exact lt_of_le_of_lt (Nat.add_le_add_left (show 200*h ≤ 2*r by have := M.mr; omega) _) no

#print axioms first_land
end KiwiLean.R404.Triangular.Five
