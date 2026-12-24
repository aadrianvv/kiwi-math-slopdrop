module

public import KiwiLean.R420.Invariant
public import KiwiLean.R420.SectionFrame

/-! # Constructing the multiplication chart in the actual face ring -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d k : ℕ} (Δ : Complex V) (θ : Fin d → V → ℝ)
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ 1

structure Inputs (k : ℕ) : Prop where
  socle : ∃ tr, Socle U d tr
  regular : Regular (U ^ (k+1)) (l^2)
  links : Natural.Links Δ θ k l

variable {Δ θ} (p : Fin d → V → ℝ) (a : Fin d → ℝ)
local notation "φ" => translate p a

theorem cancels (r : Regular (linear Δ φ) ((descend Δ φ 1)^2)) :
    Cancels (product Δ) p 1 a := by
  intro v s h
  have e : descend Δ φ 1 * descend Δ φ v = descend Δ φ 1 * descend Δ φ 0 :=
    (degree_two Δ φ 1 v 0).mpr ⟨s,by rw [map_zero,zero_add]; exact h⟩
  have z : descend Δ φ v = 0 := by
    rw [map_zero] at e
    exact congrArg Subtype.val
      (r.cancel (a:=⟨_,Section.form_linear v⟩) (b:=0) e)
  exact (descend_ker Δ φ).le (LinearMap.mem_ker.mpr z)

theorem chart [DecidableEq V] (ip : Interpolates Δ φ) (cut : Bounded Δ (k+3))
    (hd : d = k+2+(k+2)) (h : Inputs Δ φ k) :
    Nonempty (Chart (product Δ) p (rows Δ p (k+1)) a) := by
  let _ := Canonical.finite ip
  obtain ⟨tr,soc⟩ := h.socle
  have r := Natural.regular_one soc (by omega) h.regular
  obtain ⟨m⟩ := Natural.closure soc hd cut (Section.form_linear _) h.regular h.links
  refine ⟨{
    R := Canonical.Ring Δ φ
    project := descend Δ φ
    ker := descend_ker Δ φ
    W := Natural.hidden (linear Δ φ) (k+1) (descend Δ φ 1)
    image := ?_
    table := m
    cancel := ?_
    degree := degree_two Δ φ
    unitKer := cancels p a r
  }⟩
  · rw [← same_rows Δ p (translate_span p a),image_rows]
  intro x y e hx hy
  exact congrArg Subtype.val (r.cancel (a:=⟨x,hx.1⟩) (b:=⟨y,hy.1⟩) e)

#print axioms chart
end KiwiLean.R420.Origin
