import KiwiLean.R403RelativeTrace
import KiwiLean.R403GlobalExchange

/-!
# R403 Part II: the reciprocal columns from the Part I packet data

The two-sided algebra is the joint commutant of the scalar multipliers,
the twists, and their adjoints. To be a column one only needs the twisted
intertwining laws and a finite vector for the vacuum packet. Reciprocity
is *proved* by applying the Part I twisted Plancherel identity to A*B.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

local notation "adj" => ContinuousLinearMap.adjoint

structure PacketSystem (L F H : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  v : F
  B : ℕ → L → F
  D : ℕ → L → F
  continuous_B : ∀ i, Continuous (B i)
  continuous_D : ∀ i, Continuous (D i)
  dense_B : DenseRange (fun i ↦ B i 0)
  dense_D : ∀ x, DenseRange (fun i ↦ D i x)
  lengths : ∀ i x, ‖D i x‖ = ‖B i 0‖
  R : ℕ → EndSec L F
  acts : ∀ i (φ : 𝓢(L, ℂ)), ∀ᵐ x, R i (packet φ v) x = φ x • B i x
  adjoint_acts : ∀ i (ψ : 𝓢(L, ℂ)), ∀ᵐ x, star (R i) (packet ψ v) x = ψ x • D i x
  X : ℕ → EndSec L H

namespace PacketSystem
variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H}

def tests (W : PacketSystem L F H) : Set (EndSec L H) :=
  range W.X ∪ {S | ∃ φ : 𝓢(L, ℂ), Scalar S φ}

def alg (W : PacketSystem L F H) : Subring (EndSec L H) :=
  Subring.centralizer (W.tests ∪ star '' W.tests)

lemma alg_closed (W : PacketSystem L F H) : IsClosed (W.alg : Set (EndSec L H)) :=
  (W.tests ∪ star '' W.tests).isClosed_centralizer

lemma mem_iff {T : EndSec L H} : T ∈ W.alg ↔
    (Local T ∧ ∀ i, Commute (W.X i) T) ∧ (Local (star T) ∧ ∀ i, Commute (W.X i) (star T)) := by
  constructor
  · intro ht
    have h₁ (X) (hx : X ∈ W.tests) : Commute X T := ht X (Or.inl hx)
    have h₂ (X) (hx : X ∈ W.tests) : Commute X (star T) :=
      Commute.star_right (show Commute (star X) T from ht _ (Or.inr ⟨X,hx,rfl⟩))
    exact ⟨⟨fun X φ h ↦ h₁ X (Or.inr ⟨φ,h⟩), fun i ↦ h₁ _ (Or.inl ⟨i,rfl⟩)⟩,
      ⟨fun X φ h ↦ h₂ X (Or.inr ⟨φ,h⟩), fun i ↦ h₂ _ (Or.inl ⟨i,rfl⟩)⟩⟩
  · rintro ⟨⟨hl, hx⟩, hl', hx'⟩
    rw [alg, Subring.mem_centralizer_iff]
    rintro X ((⟨i,rfl⟩ | ⟨φ,hφ⟩) | ⟨Y,(⟨i,rfl⟩ | ⟨φ,hφ⟩),rfl⟩)
    · exact hx i
    · exact hl X φ hφ
    · exact (Commute.star_left (hx' i)).eq
    · exact (Commute.star_left (hl' Y φ hφ)).eq

lemma adjoint_mem {T : EndSec L H} (ht : T ∈ W.alg) : star T ∈ W.alg := by
  rw [mem_iff, star_star]
  exact (mem_iff.mp ht).symm

lemma projection_mem {T : EndSec L H} (ht : IsSelfAdjoint T)
    (hl : Local T) (hc : ∀ i, Commute (W.X i) T) : T ∈ W.alg := by
  rw [mem_iff, ht.star_eq]
  exact ⟨⟨hl,hc⟩, hl, hc⟩

structure Intertwines (W : PacketSystem L F H) (A : Sections L F →L[ℂ] Sections L H) : Prop where
  scalar : ∀ {Z : EndSec L F} {Y : EndSec L H} {φ : 𝓢(L, ℂ)}, Scalar Z φ → Scalar Y φ →
    ∀ f, A (Z f) = Y (A f)
  scalarAdj : ∀ {Z : EndSec L F} {Y : EndSec L H} {φ : 𝓢(L, ℂ)}, Scalar Z φ → Scalar Y φ →
    ∀ g, adj A (Y g) = Z (adj A g)
  twist : ∀ i (f : Sections L F), A (𝓕⁻ (W.R i f)) = W.X i (A (𝓕⁻ f))
  twistAdj : ∀ i (g : Sections L H), 𝓕 (adj A (W.X i g)) = W.R i (𝓕 (adj A g))

structure Pair (W : PacketSystem L F H) (A : Sections L F →L[ℂ] Sections L H)
    (a : Sections L H) : Prop extends W.Intertwines A where
  column : ∀ φ : 𝓢(L, ℂ), ∀ᵐ s, A (𝓕⁻ (packet φ W.v)) s = 𝓕⁻ φ s • a s

variable {A B : Sections L F →L[ℂ] Sections L H} {a b : Sections L H} {T : EndSec L H}

lemma Intertwines.square (h : W.Intertwines A) : A ∘L adj A ∈ W.alg := by
  apply projection_mem
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro Y φ hy
    obtain ⟨Z,hz⟩ := scalar_exists F φ
    apply ContinuousLinearMap.ext
    intro g
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, h.scalarAdj hz hy, h.scalar hz hy]
  · intro i
    apply ContinuousLinearMap.ext
    intro g
    have he := h.twist i (𝓕 (adj A g))
    rw [← h.twistAdj, fourierInv_fourier_eq, fourierInv_fourier_eq] at he
    exact he.symm

lemma Intertwines.left (h : W.Intertwines A) (ht : T ∈ W.alg) : W.Intertwines (T ∘L A) := by
  obtain ⟨⟨hl,hc⟩,hl',hc'⟩ := mem_iff.mp ht
  constructor
  · intro Z Y φ hz hy f
    rw [ContinuousLinearMap.comp_apply, h.scalar hz hy, ← mul_apply_eq_comp,
      ← (hl Y φ hy).eq]
    rfl
  · intro Z Y φ hz hy g
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, ← (hl' Y φ hy).eq,
      mul_apply_eq_comp, h.scalarAdj hz hy]
    rfl
  · intro i f
    rw [ContinuousLinearMap.comp_apply, h.twist, ← mul_apply_eq_comp, ← (hc i).eq]
    rfl
  · intro i g
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, ← (hc' i).eq,
      mul_apply_eq_comp, h.twistAdj]
    rfl

lemma Pair.packet_eq (h : W.Pair A a) {φ : 𝓢(L, ℂ)} {Y : EndSec L H}
    (hy : Scalar Y (𝓕⁻ φ)) : A (𝓕⁻ (packet φ W.v)) = Y a := by
  apply Lp.ext
  filter_upwards [h.column φ, hy a] with s h₁ h₂
  rw [h₁, h₂]

lemma Pair.left (h : W.Pair A a) (ht : T ∈ W.alg) : W.Pair (T ∘L A) (T a) := by
  refine ⟨h.toIntertwines.left ht, fun φ ↦ ?_⟩
  obtain ⟨Y,hy⟩ := scalar_exists H (𝓕⁻ φ)
  rw [ContinuousLinearMap.comp_apply, h.packet_eq hy, ← mul_apply_eq_comp,
    ← ((mem_iff.mp ht).1.1 Y _ hy).eq, mul_apply_eq_comp]
  exact hy (T a)

lemma Pair.compressed (h : W.Pair A a) (k : W.Pair B b) :
    Column (adj A ∘L B) W.v (adj A b) := by
  intro φ
  obtain ⟨Y,hy⟩ := scalar_exists H (𝓕⁻ φ)
  obtain ⟨Z,hz⟩ := scalar_exists F (𝓕⁻ φ)
  rw [ContinuousLinearMap.comp_apply, k.packet_eq hy, h.scalarAdj hz hy]
  exact hz _

def Intertwines.covariance (h : W.Intertwines A) (k : W.Intertwines B) :
    Covariance (adj A ∘L B) W.v where
  B := W.B
  D := W.D
  continuous_B := W.continuous_B
  continuous_D := W.continuous_D
  dense_B := W.dense_B
  dense_D := W.dense_D
  lengths := W.lengths
  R := W.R
  acts := W.acts
  adjoint_acts := W.adjoint_acts
  commutes := by
    intro i f
    rw [ContinuousLinearMap.comp_apply, k.twist, h.twistAdj]
    rfl

theorem Pair.reciprocity (h : W.Pair A a) (k : W.Pair B b) :
    ‖adj A b‖ = ‖adj B a‖ := by
  apply (h.toIntertwines.covariance k.toIntertwines).trace_eq (h.compressed k)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  exact k.compressed h

def system (W : PacketSystem L F H) : ColumnSystem (Sections L F) (Sections L H) where
  alg := W.alg
  closed := W.alg_closed
  adj_mem := adjoint_mem
  pair := W.Pair
  left := fun ht h ↦ h.left ht
  square := fun h ↦ h.toIntertwines.square
  swap := fun h k ↦ h.reciprocity k

#print axioms Pair.reciprocity
#print axioms system

end PacketSystem
end KiwiLean.R403.Trace
