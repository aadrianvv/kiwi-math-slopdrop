import KiwiLean.R404.FiveOrder
import KiwiLean.R404.FiveFirstPrice
import KiwiLean.R404.RimFan

/-! Stop the five paths twice. The hidden inner configuration
certifies their order at the outer stop. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates Clock
open Shore (Mesh unsafeCut Slice sliced firstSide unsafe_reads)
open scoped Classical

structure Fan (R Q m l h : ℕ) (u : Fin 5 → Site) (ω : Config) where
  trace : Fin 5 → Set Site
  disjoint : Pairwise (Disjoint on trace)
  sub : ∀ i, trace i ⊆ boxAround 0 Q
  pure : ∀ i, ∀ x ∈ trace i, ω x = kind i
  src : Fin 5 → Site
  rim : ∀ i, latticeDist 0 (src i) = R
  outside : ∀ i, trace i ⊆ insert (src i) (boxAround 0 R)ᶜ
  apart : ∀ i j, i ≠ j → ∀ x ∈ trace i, latticeDist 0 x ≤ R+m →
    ∀ y ∈ trace j, 2*m < latticeDist x y
  tip : Fin 5 → Site
  edge : ∀ i, latticeDist 0 (tip i) = Q
  mark : ∀ i, tip i ∈ boxAround (u i) h
  road : ∀ i, Walk (trace i) (src i) (tip i)
  spread : ∀ i j, i ≠ j → ∀ y ∈ trace j, 2*l < latticeDist (tip i) y
  layout : Layout Q l tip

def fan (R Q m l h : ℕ) (u : Fin 5 → Site) := {ω | Nonempty (Fan R Q m l h u ω)}

variable {s R Q T m l r n a k h : ℕ} {u : Fin 5 → Site} {ω : Config}

theorem fan_reads : ReadsColors (boxAround 0 Q) (fan R Q m l h u) := by
  have move {ω η : Config} (e : EqOn ω η (boxAround 0 Q))
      (yes : ω ∈ fan R Q m l h u) : η ∈ fan R Q m l h u := by
    obtain ⟨F⟩ := yes
    exact ⟨{ F with pure := fun i z hz => (e (F.sub i hz)).symm.trans (F.pure i z hz) }⟩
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
    (hit : ω ∈ possible s T) :
    ∃ j : Fin 5 → ↥(cutGrid Q (Q/D) D), ω ∈ fan R Q m l (Q/D) (fun i => (j i).val) := by
  obtain ⟨ν,eq,f,⟨b,c,ne,bb,cc⟩,⟨A⟩⟩ := hit
  have hitR := safe_on_band M sp wide safe eq
  have hitQ := safe_on_band L sp (by omega) free eq
  have rp : 4 ≤ R := by have := M.mp; have := M.mr; have := M.rr; omega
  choose t far road using A.path
  have low (i : Fin 5) : latticeDist 0 (spoke i) = 1 := by fin_cases i <;> rfl
  have slices (i : Fin 5) : Nonempty (Slice true Q (A.region i) (spoke i) (t i)) :=
    sliced (road i) (by simp [firstSide,low]; omega) (by simp [firstSide,far]; omega)
  let P i := (slices i).some
  let x i := (P i).hit
  have radius (i : Fin 5) : latticeDist 0 (x i) = Q := (P i).on_edge
  have sep (i j : Fin 5) (diff : i ≠ j) (y : Site) (hy : y ∈ (P j).region) :
      2*l < latticeDist (x i) y :=
    (P i).separated (P j) (A.disjoint diff) (A.pure i) (A.pure j)
      (.inl (by rw [low]; omega)) (.inr (by rw [far]; omega)) (.inl (by rw [low]; omega))
      L hitQ (P i).walk.target_mem (by rw [Slice.on_edge]; omega) (by rw [Slice.on_edge]; omega) hy
  have del (d : Fin 5) (alt : alternatingAfter f d) : Deletion Q x f d := by
    obtain ⟨col,y,dy⟩ := alt
    have order : ∀ d : Fin 5, ∀ i j : Fin 4, i < j → d.succAbove i < d.succAbove j := by decide
    have inc : StrictMono d.succAbove := fun i j h => order d i j h
    let B : Threads ν {z | latticeDist 0 z = Q} := {
      direction := fun i => dir (d.succAbove i)
      ordered := fun i j le => inc le
      first := y
      region := fun i => (P (d.succAbove i)).region
      disjoint := fun {i j} e => (A.disjoint (inc.injective.ne e)).mono (P _).sub (P _).sub
      colored := fun i z hz =>
        ⟨(A.inside _ ((P _).sub hz)).2,(A.pure _ _ ((P _).sub hz)).trans (dy i)⟩
      reaches := fun i => ⟨_,(P _).on_edge,(P _).walk⟩ }
    have land (i : Fin 4) : Walk (B.region i ∩ insert (x (d.succAbove i)) (boxAround 0 (Q-1)))
        (neighbor (B.direction i)) (x (d.succAbove i)) := by
      refine (P _).walk.mono ?_
      intro z hz
      refine ⟨hz,?_⟩
      rcases (P _).stopped hz with e|lo
      · exact .inl e
      exact .inr (show latticeDist 0 z ≤ Q-1 by have : latticeDist 0 z < Q := lo; omega)
    obtain ⟨σ,sorted,v,col'⟩ := sorted_alternating (by omega : 2 ≤ Q) B
      (x ∘ d.succAbove) (fun _ => radius _) land
    exact ⟨col,_,fun i => d.succAbove_ne (σ i),sorted,v,fun i => (dy _).trans (col' i)⟩
  obtain ⟨π,col,_,⟨layout⟩⟩ := sorted_layout (by omega : 2 ≤ Q) radius
    (m:=l) (fun i j diff => sep _ _ diff _ (P j).walk.target_mem) ne (del b bb) (del c cc)
  let h := Q/D
  have hp : 0 < h := Nat.div_pos big dp
  have scale : 2*Q ≤ 160*D*h := by
    have := Nat.mod_add_div Q D
    have left := Nat.mod_lt Q dp
    have right := Nat.le_mul_of_pos_right D hp
    rw [mul_assoc]; dsimp [h] at *; omega
  choose u grid mark using fun i => cutGrid_cover scale hp dp (x:=x i)
    (by rw [radius]; omega) (by rw [radius]; omega)
  have inner (i : Fin 5) : Nonempty (Slice false R (P i).region (x i) (spoke i)) :=
    sliced (P i).walk.symm (by simp [firstSide,radius]; omega)
      (by simp [firstSide,low]; omega)
  let X i := (inner i).some
  have pair {i j : Fin 5} (diff : i ≠ j) : Disjoint (P i).region (P j).region :=
    (A.disjoint diff).mono (P _).sub (P _).sub
  refine ⟨fun i => ⟨u (π i),grid _⟩,⟨⟨fun i => (X (π i)).region,
    fun i j diff => (pair (π.injective.ne diff)).mono (X _).sub (X _).sub,
    fun i z hz => (P _).inside ((X _).sub hz),?_,fun i => (X (π i)).hit,
    fun _ => Slice.on_edge _,?_,?_,x ∘ π,fun _ => radius _,fun _ => mark _,
    fun _ => (X _).walk.symm,fun i j diff y hy => sep _ _ (π.injective.ne diff) y ((X _).sub hy),
    layout⟩⟩⟩
  · intro i z hz
    have := (X (π i)).outside z hz
    exact (eq (show ¬latticeDist 0 z ≤ s-1 by omega)).trans
      ((A.pure _ _ ((P _).sub ((X _).sub hz))).trans (col _))
  · intro i z hz
    rcases (X _).stopped hz with e|lo
    · exact .inl e
    exact .inr (not_le.mpr (show R < latticeDist 0 z from lo))
  intro i j diff z hz near y hy
  have sm := (X (π i)).outside z hz
  exact (X _).separated (X _) (pair (π.injective.ne diff))
    (fun z hz => A.pure _ z ((P _).sub hz)) (fun z hz => A.pure _ z ((P _).sub hz))
    (.inr (by rw [radius]; omega)) (.inl (by rw [low]; omega))
    (.inr (by rw [radius]; omega)) M hitR hz (by omega) near hy

#print axioms fan_cover
end KiwiLean.R404.Triangular.Five
