import KiwiLean.R404.Dec26DualFrame
import KiwiLean.R404.Dec26TwoWireTrim
import KiwiLean.R404.Dec26SharpPortStability

/-! Any two separated interior or boundary ports may be wired on the
*same* field, but not simply erased at zero cost.  Last-arm trimming
bounds the discrepancy by the true three-arm aperture-loss event.
Entire connected cores are allowed to be deleted from the random region. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead MeasureTheory KiwiLean.R398.Arm GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def filled (E A B:Set Site):Prop:=
  across (((E\(A∪B))∪B)∪A) A B

theorem filled_erase (E A B:Set Site) (off:Disjoint A B)
    (apart:∀a∈A,∀b∈B,¬adjacent a b):
    filled E A B ↔ across (E\(A∪B)) (shore A) (shore B):=
  two_wire_trim off apart

theorem original_le_wired {E A B P Q:Set Site}(p:P⊆A)(q:Q⊆B):
    across E P Q→filled E A B:=by
  rintro ⟨x,px,y,qy,w⟩
  refine ⟨x,p px,y,q qy,w.mono ?_⟩
  intro z hz
  by_cases a:z∈A
  · exact Or.inr a
  by_cases b:z∈B
  · exact Or.inl (Or.inr b)
  exact Or.inl (Or.inl ⟨hz,fun v=>v.elim a b⟩)

theorem wired_le_large {E A B P Q:Set Site} (off:Disjoint A B)
    (apart:∀a∈A,∀b∈B,¬adjacent a b)(p:shore A⊆P)(q:shore B⊆Q):
    filled E A B→across E P Q:=by
  intro h
  obtain ⟨x,hx,y,hy,w⟩:=(filled_erase _ _ _ off apart).mp h
  exact ⟨x,p hx,y,q hy,w.mono sdiff_subset⟩

def core (D P:Rect)(k:ℕ):Set Site := (P.grow k).sites ∩ D.sites
def wireRead (D P Q:Rect)(k:ℕ)(c:Bool)(ω:Config):Prop :=
  filled (D.sites∩{z|ω z=c}) (core D P k) (core D Q k)

theorem shore_core {D P:Rect}{k r:ℕ}(kr:k<r):
    shore (core D P k)⊆(P.grow r).sites:=by
  rintro ⟨x,y⟩ ⟨⟨a,b⟩,h,e⟩
  have E:=(Frame.enum_adjacent x y a b).mp e
  have ⟨h1,h2,h3,h4⟩:=h.1
  dsimp only [Rect.grow] at h1 h2 h3 h4
  change _ ∧ _ ∧ _ ∧ _
  dsimp only [Rect.grow]
  omega

theorem wired_agrees {D P Q:Rect}{k r:ℕ}(pin:P.inside D)(qin:Q.inside D)(kr:k<r)
    (off:Disjoint (core D P k) (core D Q k))
    (apart:∀a∈core D P k,∀b∈core D Q k,¬adjacent a b) {ω:Config}
    (good:ω∉SingleMove.charge D P Q r)(c:Bool):
    wireRead D P Q k c ω ↔ SingleMove.linkRead D P Q c ω:=by
  have p:P.sites⊆core D P k:=fun z hz=>⟨P.self_grow k hz,Rect.inside_sub pin hz⟩
  have q:Q.sites⊆core D Q k:=fun z hz=>⟨Q.self_grow k hz,Rect.inside_sub qin hz⟩
  refine ⟨?_,original_le_wired p q⟩
  intro wire
  have big:=wired_le_large off apart (shore_core kr) (shore_core kr) wire
  have same:across (D.sites∩{z|ω z=c}) (P.grow r).sites (Q.grow r).sites ↔
      SingleMove.linkRead D P Q c ω :=not_not.mp (fun h=>good ⟨c,h⟩)
  exact same.mp big

theorem wired_panel_price {I:Type*} [Fintype I] (D P Q:I→Rect)(k r:I→ℕ)
    (pin:∀i,(P i).inside (D i))(qin:∀i,(Q i).inside (D i))(kr:∀i,k i<r i)
    (off:∀i,Disjoint (core (D i) (P i) (k i)) (core (D i) (Q i) (k i)))
    (apart:∀i,∀a∈core (D i) (P i) (k i),∀b∈core (D i) (Q i) (k i),¬adjacent a b)
    (prog:(I→Bool→Prop)→Prop):
    (siteLaw critical).real {ω|¬(prog (fun i c=>wireRead (D i) (P i) (Q i) (k i) c ω) ↔
        prog (fun i c=>SingleMove.linkRead (D i) (P i) (Q i) c ω))} ≤
      ∑i, (siteLaw critical).real (SingleMove.charge (D i) (P i) (Q i) (r i)):=by
  apply (measureReal_mono (μ:=siteLaw critical) (s₂:=⋃i,SingleMove.charge (D i) (P i) (Q i) (r i)) ?_ (measure_ne_top _ _)).trans
    (measureReal_iUnion_fintype_le _)
  intro ω h
  by_contra n
  exact h (Iff.of_eq (congrArg prog (funext fun i=>funext fun c=>propext
    (wired_agrees (pin i) (qin i) (kr i) (off i) (apart i)
    (fun bad=>n (mem_iUnion.mpr ⟨i,bad⟩)) c))))

#print axioms filled_erase
#print axioms wired_agrees
#print axioms wired_panel_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

