module

public import KiwiLean.R420.VertexFigure

/-! # The exposed proper faces of a vertex figure are the link -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.Koszul Module
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] {d : ℕ} {θ : Fin d → V → ℝ} {v : V}
    {Δ : Complex V} {x : V → ℝ}
    (pk : Peak v x)
    (G : PolyGraph (Submodule.span ℝ (Set.range (prepend 1 θ))) (adjacent Δ))
    (hx : x ∈ Submodule.span ℝ (Set.range θ))
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))
local notation "H" => Submodule.span ℝ (Set.range θ)
local notation "π" => restrict Δ v x

include pk G hx

theorem local_nonneg {b : V → ℝ} (hb : b ∈ B) (nn : ∀ i, 0 ≤ π b i) :
    ∀ i, 0 ≤ (b - b v • x) i := by
  let c := b - b v • x
  have zero : c v = 0 := by simp [c,pk.apex]
  intro i
  by_contra! h
  have m : c ∈ B := (B).sub_mem hb ((B).smul_mem _ (Section.angular_le θ hx))
  obtain ⟨j,e,r⟩ := G.rise _ ((B).neg_mem m) v i (by
    simp only [Pi.neg_apply,zero,neg_zero]; exact neg_pos.mpr h)
  rw [Pi.neg_apply,Pi.neg_apply,zero,neg_zero,neg_pos] at r
  have ne : v ≠ j := by rintro rfl; exact r.ne zero
  let w : Δ.Neighbors v := ⟨j,ne,e⟩
  exact (nn w).not_gt (div_neg_of_neg_of_pos r (pos pk w))

theorem centered {e : ℕ} {φ : Fin e → Δ.Neighbors v → ℝ}
    (z : Centered θ) (frame : (H).map π = Submodule.span ℝ (Set.range φ)) :
    Centered φ := by
  intro b hb nn
  rw [← frame] at hb
  obtain ⟨c,hc,rfl⟩ := hb
  have eq := z _ ((H).sub_mem hc ((H).smul_mem _ hx))
    (local_nonneg pk G hx (Section.angular_le θ hc) nn)
  rw [sub_eq_zero.mp eq,map_smul,self pk,smul_zero]

theorem boundary [Fintype V] (bd : Boundary Δ B) : Boundary (Δ.link v) ((B).map π) := by
  intro s
  constructor
  · intro face
    obtain ⟨b,hb,nn,⟨j,hj⟩,eq⟩ := (bd _).mp (show Δ.face (Stars.join Δ v s) from face)
    have z : b v = 0 := (eq _).mp (Finset.mem_insert_self _ _)
    have ev (i : Δ.Neighbors v) : π b i = b i.val / (1-x i.val) := by simp [restrict,z]
    have nz : π b ≠ 0 := by
      intro h
      have h' := proportional pk G hx hb h
      rw [z,zero_smul] at h'
      exact hj.ne' (congrFun h' j)
    have valid (i) : 0 ≤ π b i := by rw [ev]; exact div_nonneg (nn _) (pos pk i).le
    refine ⟨_,⟨_,hb,rfl⟩,valid,?_,?_⟩
    · by_contra! h
      exact nz (funext fun i => le_antisymm (h i) (valid i))
    intro i
    rw [ev,div_eq_zero_iff,or_iff_left (pos pk i).ne',← eq]
    simp [Stars.join,i.property.1.symm,i.property]
  rintro ⟨_,⟨b,hb,rfl⟩,nn,⟨i,hi⟩,zero⟩
  have e (w : Δ.Neighbors v) : w ∈ s ↔ (b - b v • x) w.val = 0 := by
    rw [zero]
    exact div_eq_zero_iff.trans (or_iff_left (pos pk w).ne')
  let t := Finset.univ.filter fun j => (b - b v • x) j = 0
  have h : Δ.face t := (bd _).mpr ⟨_,(B).sub_mem hb ((B).smul_mem _ (Section.angular_le θ hx)),
    local_nonneg pk G hx hb nn,⟨i.val,(div_pos_iff_of_pos_right (pos pk i)).mp hi⟩,
    fun j => by simp [t]⟩
  apply Δ.down _ h
  refine Finset.insert_subset_iff.mpr ⟨by simp [t,pk.apex],?_⟩
  intro j hj
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e w).mp hw⟩

#print axioms centered
#print axioms boundary
end KiwiLean.R420.Figure
