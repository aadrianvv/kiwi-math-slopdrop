import KiwiLean.S0002.PhysicalFramePhase
import KiwiLean.S0002.PackedPhysicalFourier

/-! Exact reflection parity in the outer stereographic coordinate. An
optional sign of the physical plane basis is absorbed by the proven O(2)
action; the real coefficients themselves are unchanged by the ambient
coordinate reflection. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Perturbation CircleLaurent StereographicFrame PackedPhysicalFourier

def flip₀ (x : Vec) : Vec := ![-x 0,x 1,x 2]

private theorem circle_flip (e g : Vec) (t : ℝ) :
    circle (flip₀ e) (flip₀ g) t=flip₀ (circle e g t) := by
  ext i;fin_cases i <;> simp [flip₀,circle]
  ring

private theorem flip_inv (x n : Vec) (h : ℝ) :
    rIn h (flip₀ x)=rIn h x ∧ tIn (flip₀ x)=tIn x ∧
    drIn h (flip₀ x) (flip₀ n)=drIn h x n ∧ dtIn (flip₀ x) (flip₀ n)=dtIn x n := by
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp [rIn,tIn,drIn,dtIn,flip₀] <;> ring

theorem qStar_spatial_flip (e g n : Vec) : qStar (flip₀ e) (flip₀ g) (flip₀ n)=qStar e g n := by
  have E : physicalF (flip₀ e) (flip₀ g)=physicalF e g := by
    funext t;unfold physicalF perturbation fIn
    rw [circle_flip,(flip_inv _ n _).1,(flip_inv _ n (1/2)).2.1]
  have N : physicalA (flip₀ e) (flip₀ g) (flip₀ n)=physicalA e g n := by
    funext t;unfold physicalA
    rw [circle_flip,actual_normal,actual_normal];unfold aIn
    obtain ⟨h0,h1,h2,h3⟩ := flip_inv (circle e g t) n (1/2)
    rw [h0,h1,h2,h3]
  have F : amp (Fpoly (flip₀ e) (flip₀ g))=amp (Fpoly e g) := by
    funext m;rw [amplitude_F,amplitude_F,E]
  have A : amp (Apoly (flip₀ e) (flip₀ g) (flip₀ n))=amp (Apoly e g n) := by
    funext m;rw [amplitude_A,amplitude_A,N]
  simp only [qStar,F,A]

theorem qStar_neg_frame_first (e g n : Vec) : qStar (-e) g n=qStar e g n := by
  simpa using qStar_phase e g n (-1) 0 (-1) (by norm_num) (Or.inr rfl)

theorem chart_qStar_even_outer (p q : ℝ) :
    qStar (chartE (-p) q) (chartG (-p) q) (chartN (-p) q)=
    qStar (chartE p q) (chartG p q) (chartN p q) := by
  have E : chartE (-p) q= -flip₀ (chartE p q) := by
    ext i;fin_cases i <;> simp [chartE,StereographicFrame.E,divide,D,flip₀] <;> ring
  have G : chartG (-p) q=flip₀ (chartG p q) := by
    ext i;fin_cases i <;> simp [chartG,StereographicFrame.G,divide,D,flip₀]
    ring
  have N : chartN (-p) q=flip₀ (chartN p q) := by
    ext i;fin_cases i <;> simp [chartN,StereographicFrame.N,divide,D,flip₀]
    ring
  rw [E,G,N,qStar_neg_frame_first,qStar_spatial_flip]

#print axioms qStar_spatial_flip
#print axioms chart_qStar_even_outer
end
end KiwiLean.S0002.PhysicalFourier
