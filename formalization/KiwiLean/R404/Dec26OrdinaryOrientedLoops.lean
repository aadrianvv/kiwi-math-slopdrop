import KiwiLean.R404.Dec26OrdinaryHoneycombInterface
import KiwiLean.R404.Dec26OrdinaryLoopReversalMetric
import Mathlib.Topology.UnitInterval

/-! Reverse genuine finite honeycomb interfaces as entire parametrized
loops, not just as sets of visited points. The clock may start at any
phase, is strictly increasing (no reversal or collapsed interval), and advances exactly one
period. Coordinate embeddings may map into the compactified plane. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set unitInterval KiwiLean.R404.OrdinaryLoopMetric
open KiwiLean.R398 (flipColors)
open scoped unitInterval
variable {X : Type*}

def clockFlip : I ≃ I := symmHomeomorph.toEquiv

def portraits (draw : Step → ℝ → X) (p : ℤ) (a : ℤ → Step) : Curve I X :=
  {γ | ∃ h : I → ℝ, Continuous h ∧ StrictMono h ∧ h 1 = h 0 + p ∧
    ∀ t : I, ∀ k : ℤ, (k:ℝ) ≤ h t → h t ≤ k+1 → γ t = draw (a k) (h t-k)}

theorem portrait_back (draw : Step → ℝ → X)
    (rev : ∀ e u, draw (reverse e) u = draw e (1-u)) {p : ℤ} {a : ℤ → Step} {γ : I → X}
    (mem : γ ∈ portraits draw p a) : γ ∘ clockFlip ∈ portraits draw p (back a) := by
  obtain ⟨h,hc,hm,hp,read⟩ := mem
  refine ⟨(fun t => -h (σ t)),(hc.comp continuous_symm).neg,?_,?_,?_⟩
  · intro u v uv
    exact neg_lt_neg (hm (symm_lt_symm.mpr uv))
  · simp only [symm_zero,symm_one]
    linarith only [hp]
  · intro t k k₁ k₂
    have d : ((-k-1 : ℤ) : ℝ) = -(k:ℝ)-1 := by push_cast;rfl
    have old := read (σ t) (-k-1) (by rw [d];linarith only [k₂]) (by rw [d];linarith only [k₁])
    change γ (σ t) = draw (reverse (a (-k-1))) (-h (σ t)-k)
    rw [rev,old]
    congr 1
    rw [d]
    ring

theorem portraits_back (draw : Step → ℝ → X)
    (rev : ∀ e u, draw (reverse e) u = draw e (1-u)) (p : ℤ) (a : ℤ → Step) :
    portraits draw p (back a) = turnCurve clockFlip (portraits draw p a) := by
  ext f
  constructor
  · intro hf
    have h := portrait_back draw rev hf
    rw [back_back] at h
    exact ⟨f ∘ clockFlip,h,by funext t;exact congrArg f (symm_symm t)⟩
  · rintro ⟨g,hg,rfl⟩
    exact portrait_back draw rev hg

def allLoops (draw : Step → ℝ → X) (w : Config) : Family I X :=
  {L | ∃ (p : ℤ) (a : ℤ → Step), IsCycle p w a ∧ L = portraits draw p a}

theorem oriented_ensemble_flip (draw : Step → ℝ → X)
    (rev : ∀ e u, draw (reverse e) u = draw e (1-u)) (w : Config) :
    allLoops draw (flipColors w) = turnFamily clockFlip (allLoops draw w) := by
  ext L
  constructor
  · rintro ⟨p,a,c,rfl⟩
    use portraits draw p (back a)
    refine ⟨⟨p,back a,(cycles_flip_iff p w a).mp c,rfl⟩,?_⟩
    rw [←portraits_back draw rev,back_back]
  · rintro ⟨H,⟨p,a,c,rfl⟩,rfl⟩
    exact ⟨p,back a,c.flipped,(portraits_back draw rev p a).symm⟩

#print axioms oriented_ensemble_flip
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

