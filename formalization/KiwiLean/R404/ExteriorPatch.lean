import KiwiLean.R404.ExteriorArms
import KiwiLean.R404.GateRouting

/-! Localize each external arm to a specified landing patch. The
centre remains free for the independent four-arm test. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set KiwiLean.R398.Arm
open scoped Classical

def anchored (n : ℕ) (z : Site) (R m h : ℕ) (u : Bool → Bool → Site) : Set Config :=
  {ω | ∃ A : Exterior n z R m ω, ∀ s t, A.hit s t ∈ boxAround (u s t) h}

def centre (z : Site) (h : ℕ) : Set Config :=
  shiftConfig z ⁻¹' cross h (34*h) (34*h)

variable {n R m h : ℕ} {z : Site} {ω ν : Config} {u : Bool → Bool → Site}

def Exterior.transfer (A : Exterior n z R m ω)
    (ok : ∀ s t, ∀ x ∈ A.region s t, ν x = !s) : Exterior n z R m ν :=
  { A with colour := ok }

theorem anchored_reads (n : ℕ) (z : Site) (R m h : ℕ) (u : Bool → Bool → Site) :
    ReadsColors (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x}) (anchored n z R m h u) := by
  have move {ω ν : Config} (he : EqOn ω ν (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x}))
      (yes : ω ∈ anchored n z R m h u) : ν ∈ anchored n z R m h u := by
    obtain ⟨A,near⟩ := yes
    refine ⟨A.transfer ?_,near⟩
    intro s t x hx
    refine (he (show x ∈ _ ∩ {x | R ≤ latticeDist z x} from ⟨A.board s t hx,?_⟩)).symm.trans
      (A.colour s t x hx)
    rcases A.outer s t hx with eq|out
    · exact (eq.symm ▸ A.edge s t).ge
    exact (lt_of_not_ge (show ¬latticeDist z x ≤ R from out)).le
  exact fun {_ _} he => ⟨move he,move he.symm⟩

theorem centre_reads (z : Site) (h : ℕ) : ReadsColors (boxAround z (69*h)) (centre z h) := by
  intro ω ν he
  apply cross_reads
  intro x hx
  apply he
  have d : latticeDist 0 x ≤ h+34*h+34*h := hx
  change latticeDist z (z+x) ≤ 69*h
  simpa only [latticeDist,sub_zero,add_sub_cancel_left] using
    (show latticeDist 0 x ≤ 69*h by omega)

end KiwiLean.R404.Triangular.Nolin.Gates
