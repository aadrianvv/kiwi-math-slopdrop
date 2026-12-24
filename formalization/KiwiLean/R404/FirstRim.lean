import KiwiLean.R404.CutSeparation
import KiwiLean.R404.CutPrice
import KiwiLean.R404.SquareWires
import KiwiLean.R404.ExteriorToggle
import KiwiLean.R404.HexClip

/-! Stop the four arms from outside at a fixed rim. Select four
boundary patches, then wire those patches artificially to the four
spokes. The interior colouring is fixed for the entire selected
event, so colour switching will only charge exterior bits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Switch Nolin.Gates
open scoped Classical

variable {s R T m r n h : ℕ} {ω : Config} {u : Fin 4 → Site}

def labels : Fin 4 ≃ Ix := Fintype.equivOfCardEq (by simp [Ix])

structure Landed (R T h : ℕ) (u : Fin 4 → Site) (ω : Config) where
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  pure : ∀ i, ∀ q ∈ region i, ω q = dye (labels i)
  range : ∀ i, ∀ q ∈ region i, R ≤ latticeDist 0 q ∧ latticeDist 0 q ≤ T
  touch : Fin 4 → Site
  edge : ∀ i, latticeDist 0 (touch i) = R
  mark : ∀ i, latticeDist (u i) (touch i) ≤ h
  spread : Pairwise (fun i j => 200*h < latticeDist (touch i) (touch j))
  clear : ∀ i, min (touch i).1.natAbs (touch i).2.natAbs + 200*h < R
  path : ∀ i, ∃ t, latticeDist 0 t = T ∧ Walk (region i) (touch i) t

def landed (R T h : ℕ) (u : Fin 4 → Site) := {ω | Nonempty (Landed R T h u ω)}

theorem first_land (M : Mesh R m r n) (start : 2*s ≤ R) (finish : 2*R ≤ T)
    (tiny : 100*h ≤ m) (hp : 1 ≤ h) {D : ℕ} (dp : 1 ≤ D) (size : 2*R ≤ 160*D*h)
    (safe : ω ∉ unsafeCut R m r n) (arms : ω ∈ phaseEvent 2 0 s T) :
    ∃ f : Fin 4 → ↥(cutGrid R h D), ω ∈ landed R T h (fun i => (f i).val) := by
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
  choose v grid mark using fun i : Fin 4 => cutGrid_cover size hp dp (x:=(P (labels i)).hit)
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

theorem fixed_wires (hp : 1 ≤ h) (eligible : (landed R T h u).Nonempty) :
    ∃ ν : Config, landed R T h u ⊆ {ω | fill ν R ω ∈ stars T} := by
  obtain ⟨_,⟨F⟩⟩ := eligible
  have sep : Pairwise fun i j => 100*(2*h) < latticeDist (F.touch i) (F.touch j) := by
    simpa only [← mul_assoc,show 100*2 = (200:ℕ) by decide] using F.spread
  have clear (i : Fin 4) : min (F.touch i).1.natAbs (F.touch i).2.natAbs + 100*(2*h) < R := by
    rw [← mul_assoc]; exact F.clear i
  obtain ⟨σ,V,dis,sub,conn,touch⟩ := patch_wires F.touch (by omega : 1 ≤ 2*h) F.edge sep clear
  let col i := dye (labels (σ i))
  let ν : Config := fun x => if e : ∃ i, x ∈ V i then col e.choose else false
  refine ⟨ν,?_⟩
  rintro ω ⟨A⟩
  let U (i : Fin 4) := V i ∪ A.region (σ i)
  have large := clear 0
  have cross (i j : Fin 4) : Disjoint (V i) (A.region j) :=
    disjoint_left.mpr fun _ hv ha => (sub i hv).2.1.not_ge (A.range j _ ha).1
  have apart : Pairwise (Disjoint on U) := by
    intro i j ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis ne,cross i _⟩,
       disjoint_union_right.mpr ⟨(cross j _).symm,A.disjoint (σ.injective.ne ne)⟩⟩
  have start (i : Fin 4) : ∃ t, latticeDist 0 t = T ∧ Walk (U i) (spoke i) t := by
    obtain ⟨x,hx,w⟩ := A.path (σ i)
    have dist := latticeDist_triangle (F.touch (σ i)) (u (σ i)) (A.touch (σ i))
    rw [latticeDist_comm _ (u _)] at dist
    have near : latticeDist (F.touch (σ i)) (A.touch (σ i)) ≤ 2*h := by
      have := A.mark (σ i)
      have := F.mark (σ i)
      omega
    obtain ⟨q,hq,e⟩ := touch i (A.touch (σ i)) near (A.edge _)
    have enter : Walk (U i) (spoke i) (A.touch (σ i)) :=
      ((conn i q hq).mono subset_union_left).tail e (.inr w.1)
    exact ⟨x,hx,enter.trans (w.mono subset_union_right)⟩
  let C i := {x | Walk (U i) (spoke i) x}
  have cu (i : Fin 4) : C i ⊆ U i := fun _ h => Walk.target_mem h
  have outer : R ≤ T := by obtain ⟨_,e,w⟩ := A.path 0; exact (A.range _ _ w.target_mem).1.trans e.le
  refine ⟨⟨col,balanced_dye (σ.trans labels),C,
    fun i j ne => (apart ne).mono (cu i) (cu j),?_,?_,?_,?_,?_⟩⟩
  · intro i x hx
    rcases cu i hx with w | w
    · obtain ⟨pos,inner,_⟩ := sub i w
      refine ⟨inner.le.trans outer,?_⟩
      rintro (eq : x = 0)
      rw [eq] at pos; exact (lt_irrefl 0) pos
    obtain ⟨pos,bound⟩ := A.range _ _ w
    refine ⟨bound,?_⟩
    rintro (eq : x = 0)
    rw [eq,latticeDist_self] at pos; omega
  · intro i x hx
    rcases cu i hx with w | w
    · have e : ∃ j, x ∈ V j := ⟨i,w⟩
      have same : e.choose = i := by
        by_contra ne
        exact disjoint_left.mp (dis ne) e.choose_spec w
      simp only [fill,ite_eq_left (sub i w).2.1,ν,dite_eq_left e,same]
    exact (ite_eq_right (not_lt.mpr (A.range _ _ w).1)).trans (A.pure _ _ w)
  · intro i x hx adj
    rcases cu i hx with w | w
    · exact (sub i w).2.2 (radius_one adj)
    have := (A.range _ _ w).1.trans (adjacent_latticeDist_le_one adj)
    omega
  · intro i x hx
    exact Walk.mono inter_subset_right ((show Walk (U i) (spoke i) x from hx).restrict_of_component
      (V:=C i) (fun _ hw => hw))
  intro i
  obtain ⟨x,hx,w⟩ := start i
  exact ⟨x,w,hx⟩

#print axioms first_land
#print axioms fixed_wires
end KiwiLean.R404.Triangular.Shore
