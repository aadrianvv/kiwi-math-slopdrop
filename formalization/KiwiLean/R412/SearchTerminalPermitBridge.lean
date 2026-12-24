import KiwiLean.R412.SearchTerminalPermit
import KiwiLean.R412.SearchTerminalPhysicalSharing

/-! The exact finite preflight and crowded predicate are the original
Bins methods, on the real list of static names and actual dynamic
report. The dependent edge enumeration is a bijection, not a sampled
or restricted list of prices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact
open scoped Classical
variable {n a l M k : ℕ} {E : Type} [Fintype E] [DecidableEq E]

private theorem permit_def {X E A : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] (Z : Bins X E A) (l M k : ℕ) :
    Z.permit l M k=true ↔
      (1≤Z.C ∧ 0<Z.B ∧ (∀ x y,Z.d x y≤2^l) ∧
       ∀ i,1≤Z.width i ∧ (∀ f,0≤((Z.names i).cuts Z.S).cost f) ∧
       (∀ x,0≤Z.w i x ∧ Z.w i x≤Z.B) ∧
       (∀ x y,Z.d x y≤24*(M*Z.C)*k*Z.width i) ∧ verifyBalls Z.d (Z.w i) (Z.width i) Z.B=true) := by
  exact decide_eq_true_iff

theorem terminalPermit_bins (Z : Bins (Fin n) E (Fin a))
    (d : Fin n→Fin n→Fraction×ℕ) (w : Fin a→Fin n→Fraction×ℕ)
    (width : Fin a→Fraction×ℕ) (edges : Fin a→ℕ)
    (price : (i:Fin a)→Fin (edges i)→Fraction×ℕ)
    (C B powL u v : Fraction)
    (idx : ∀ i, Fin (edges i)≃(Z.names i).F)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : ∀ i x,CertifiedTape (w i x).1)
    (hr : ∀ i,CertifiedTape (width i).1) (hp : ∀ i f,CertifiedTape (price i f).1)
    (hC : CertifiedTape C) (hB : CertifiedTape B) (hL : CertifiedTape powL)
    (hM : CertifiedTape u) (hk : CertifiedTape v)
    (rd : ∀ x y,(d x y).1.read=Z.d x y) (rwgt : ∀ i x,(w i x).1.read=Z.w i x)
    (rwidth : ∀ i,(width i).1.read=Z.width i)
    (rprice : ∀ i j,(price i j).1.read=((Z.names i).cuts Z.S).cost (idx i j))
    (rc : C.read=Z.C) (rb : B.read=Z.B) (rl : powL.read=2^l) (rm : u.read=M) (rk : v.read=k) :
    (terminalPermit d w width edges price C B powL u v).1=Z.permit l M k := by
  apply Bool.eq_iff_iff.mpr
  rw [permit_def,terminalPermit_read d w width edges price C B powL u v hd hw hr hp hC hB hL hM hk]
  simp only [rd,rwgt,rwidth,rprice,rc,rb,rl,rm,rk]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  refine forall_congr' fun i=>?_ 
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  constructor
  · intro H j
    obtain ⟨q,rfl⟩:=(idx i).surjective j
    exact H q
  · intro H q
    exact H (idx i q)

private theorem over_def {X A Ω : Type} [Fintype X] [Fintype A]
    (w : A→X→ℚ) (R : A→Ω→X→X→Bool) (B : ℚ) (σ : Ω) :
    Perturbation.Exact.over w R B σ=true ↔ ∃ i x,B≤bill (w i) (R i) σ x := by
  exact decide_eq_true_iff

theorem terminalCrowding_bins (Z : Bins (Fin n) E (Fin a))
    (w : Fin a→Fin n→Fraction×ℕ) (share : Fin a→Fin n→Fin n→Bool×ℕ) (limit : Fraction)
    (c : Paint (Fin n) l M) (σ : Slots (Fin n) E l M→Fin k)
    (hw : ∀ i x,CertifiedTape (w i x).1) (hl : CertifiedTape limit)
    (rwgt : ∀ i x,(w i x).1.read=Z.w i x) (rl : limit.read=Z.limit)
    (rs : ∀ i x y,(share i x y).1=Z.share c i σ x y) :
    (terminalCrowded w share limit).1=Z.crowded c σ := by
  apply Bool.eq_iff_iff.mpr
  rw [terminalCrowded_read w share hw hl]
  unfold Bins.crowded
  rw [over_def]
  simp only [bill,rwgt,rl,rs]

#print axioms terminalPermit_bins
#print axioms terminalCrowding_bins
end KiwiLean.R412.BitWork
