import KiwiLean.R404.RingRoughBanks

/-! Positive scalar price convergence is closed under finite terminal
splits and colour complementation. This direct subtraction argument
works for an arbitrary set of primitive signals, including uncountable
collections. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {S T : Set Signal} {E R : Signal}

def Compatible (S : Set Signal) (W : Signal) : Prop :=
  ∀ F : Finset Signal, (∀ D ∈ F, D ∈ S) →
    ∃ p : ℝ, Tendsto (fun n => (siteLaw critical).real (W n ∩ common F n)) atTop (𝓝 p)

def Adjoin (S : Set Signal) (E : Signal) : Prop :=
  (∀ n, MeasurableSet (E n)) ∧ ∀ W, Compatible S W → Compatible S (fun n => W n ∩ E n)

theorem basic (h : E ∈ S) (meas : ∀ n, MeasurableSet (E n)) : Adjoin S E := by
  refine ⟨meas,fun W hw F sub => ?_⟩
  have eq (n) : W n ∩ E n ∩ common F n = W n ∩ common (insert E F) n := by
    ext; simp [common,and_assoc]
  simp only [eq]
  exact hw (insert E F) (by simpa using And.intro h sub)

theorem full : Adjoin S (fun _ => univ) := by
  exact ⟨fun _ => MeasurableSet.univ,fun W hw => by simpa⟩

theorem Adjoin.both (e : Adjoin S E) (r : Adjoin S R) :
    Adjoin S (fun n => E n ∩ R n) :=
  ⟨fun n => (e.1 n).inter (r.1 n), fun W hw => by
    simpa only [inter_assoc] using r.2 _ (e.2 W hw)⟩

theorem Adjoin.neg (e : Adjoin S E) : Adjoin S (fun n => (E n)ᶜ) := by
  refine ⟨fun n => (e.1 n).compl,fun W hw F sub => ?_⟩
  obtain ⟨p,hp⟩ := hw F sub
  obtain ⟨q,hq⟩ := e.2 W hw F sub
  refine ⟨p-q,(hp.sub hq).congr ?_⟩
  intro n
  rw [inter_right_comm (W n) (E n),inter_right_comm (W n) (E n)ᶜ,← sdiff_eq]
  exact sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ:=siteLaw critical)
    (s:=W n ∩ common F n) (e.1 n)).symm

theorem Adjoin.either (e : Adjoin S E) (r : Adjoin S R) :
    Adjoin S (fun n => E n ∪ R n) := by
  simpa only [compl_inter,compl_compl] using (e.neg.both r.neg).neg

def anyPath (F : Finset Signal) : Signal := fun n => {ω | ∃ D ∈ F, ω ∈ D n}

theorem split_paths (F : Finset Signal) (sub : ∀ D ∈ F, Adjoin S D) :
    Adjoin S (anyPath F) := by
  induction F using Finset.induction_on with
  | empty =>
    have eq : anyPath ∅ = fun _ => (univ : Set Config)ᶜ := by ext; simp [anyPath]
    rw [eq]; exact full.neg
  | @insert D F _ ih =>
    rw [Finset.forall_mem_insert] at sub
    have eq : anyPath (insert D F) = fun n => D n ∪ anyPath F n := by
      ext; simp [anyPath]
    rw [eq]; exact sub.1.either (ih sub.2)

theorem transfer (prices : PositivePrices S) (sub : ∀ D ∈ T, Adjoin S D) :
    PositivePrices T := by
  intro F h
  have start : Compatible S (fun _ => univ) := by
    intro G g
    simpa only [univ_inter] using prices G g
  have build : Compatible S (common F) := by
    induction F using Finset.induction_on with
    | empty =>
      have eq : common ∅ = fun _ => univ := by ext; simp [common]
      rw [eq]; exact start
    | @insert D F _ ih =>
      rw [Finset.forall_mem_insert] at h
      have eq : common (insert D F) = fun n => common F n ∩ D n := by
        ext; simp only [common,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert,and_comm]
      rw [eq]
      exact (sub D h.1).2 _ (ih h.2)
  have eq (n) : common ∅ n = univ := by ext; simp [common]
  simpa only [eq,inter_univ] using build ∅ (by simp)

#print axioms split_paths
#print axioms transfer
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
