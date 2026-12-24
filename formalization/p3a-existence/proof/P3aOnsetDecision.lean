import P3aOnsetAcceptComplete
import Mathlib.Data.Nat.Find

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

def onsetAcceptAt {d : ℕ} (w : Fin d → ℕ) (Q : IntPolyCode) (n : ℕ) : Bool :=
  match Encodable.decode (α := OnsetMahlerCode) n with
  | none => false
  | some p => onsetCertificateCheck w Q p

def onsetRejectAt {d : ℕ} (w : Fin d → ℕ) (i₀ : Fin d) (Q : IntPolyCode) (n : ℕ) : Bool :=
  let v := weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff) n
  decide (v≠0 ∧ v≠1)

theorem onsetAcceptAt_iff {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) (c : ℕ) (hc : 0<c) (hQ1 : Q.poly.eval 1=c) :
    (∃ n, onsetAcceptAt w Q n = true) ↔
      ∃ A : Set ℕ, 0 ∈ A ∧
        (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
            (Q.poly:ℤ⟦X⟧) := by
  constructor
  · rintro ⟨n,h⟩
    unfold onsetAcceptAt at h
    cases he : Encodable.decode (α := OnsetMahlerCode) n with
    | none => simp [he] at h
    | some C => exact onsetCertificateCheck_sound w hw Q hQ0 C (by simpa only [he] using h)
  · rintro ⟨A,hA,hAQ⟩
    obtain ⟨C,hC⟩ := onsetCertificateCheck_complete hd w hw Q c hc hQ1 A hA hAQ
    exact ⟨Encodable.encode C,by simp [onsetAcceptAt,hC]⟩

theorem onsetRejectAt_iff {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0<w i) (i₀ : Fin d)
    (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i) (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) :
    (∃ n, onsetRejectAt w i₀ Q n = true) ↔
      ¬∃ A : Set ℕ, 0 ∈ A ∧
        (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
            (Q.poly:ℤ⟦X⟧) := by
  classical
  rw [onset_numerator_realizable_iff w hw i₀ h₀ hother Q.poly (by simpa only [IntPolyCode.coeff_poly] using hQ0)]
  have he : (⇑Q.poly.coeff : ℕ→ℤ) = Q.coeff := funext (IntPolyCode.coeff_poly Q)
  rw [he]
  simp only [onsetRejectAt,decide_eq_true_eq,not_forall,not_or]

theorem onsetSearch_terminates {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) (c : ℕ) (hc : 0<c) (hQ1 : Q.poly.eval 1=c) :
    ∃ n, onsetAcceptAt w Q n = true ∨ onsetRejectAt w i₀ Q n = true := by
  classical
  rw [exists_or,(onsetAcceptAt_iff hd w hw Q hQ0 c hc hQ1),
    (onsetRejectAt_iff w hw i₀ h₀ hother Q hQ0)]
  exact em _

/-- Dovetail acceptance codes and non-Boolean coefficient witnesses.
Termination is proved; the existential proof argument is erased. -/
def onsetDecideNumerator {d : ℕ} (w : Fin d → ℕ) (i₀ : Fin d) (Q : IntPolyCode)
    (h : ∃ n, onsetAcceptAt w Q n = true ∨ onsetRejectAt w i₀ Q n = true) : Bool :=
  onsetAcceptAt w Q (Nat.find h)

theorem onsetDecideNumerator_correct {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) (c : ℕ) (hc : 0<c) (hQ1 : Q.poly.eval 1=c)
    (h : ∃ n, onsetAcceptAt w Q n = true ∨ onsetRejectAt w i₀ Q n = true) :
    onsetDecideNumerator w i₀ Q h = true ↔
      ∃ A : Set ℕ, 0 ∈ A ∧
        (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
            (Q.poly:ℤ⟦X⟧) := by
  have ha := onsetAcceptAt_iff hd w hw Q hQ0 c hc hQ1
  have hr := onsetRejectAt_iff w hw i₀ h₀ hother Q hQ0
  constructor
  · intro H
    exact ha.mp ⟨Nat.find h,H⟩
  · intro H
    rcases Nat.find_spec h with he|he
    · exact he
    · exact ((hr.mp ⟨_,he⟩) H).elim

#print axioms onsetDecideNumerator_correct
end KiwiLean.P3a
