import KiwiLean.R398.KSHexLanes
import KiwiLean.R398.KSWiredCrossing
import KiwiLean.R398.KSComponents

/-! # Colored lanes with true finite boundary wiring
For a path following bichromatic half-edges, the same-color face moves
by an ordinary triangular step, a stay, or a contact with its wired
boundary arc. Both end banks can then be removed from the resulting path.
Only local arc labels and contacts are used. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Relation KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def exposedMid (V : Set Site) (m : Mid) : Prop :=
  ∃ b : Bool, face m b∈V ∧ face m (!b)∉V

theorem exposed_of_outside {V : Set Site} {m : Mid} (act : Active V m) {b : Bool}
    (outside : face m b∉V) : exposedMid V m := by
  cases b
  · exact ⟨true,act.resolve_left outside,outside⟩
  · exact ⟨false,act.resolve_right outside,outside⟩

theorem around_pair {t : Tri} {x y : Site} (hx : around t x) (hy : around t y) (xy : x≠y) :
    ∃ k : Fin 3, (face₀ (sideAt t k)=x ∧ face₁ (sideAt t k)=y) ∨
      (face₀ (sideAt t k)=y ∧ face₁ (sideAt t k)=x) := by
  obtain ⟨p,h⟩ := t
  cases h
  · rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact (xy rfl).elim
    · exact ⟨0,Or.inl ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact ⟨1,Or.inl ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact ⟨0,Or.inr ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact (xy rfl).elim
    · exact ⟨2,Or.inl ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact ⟨1,Or.inr ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact ⟨2,Or.inr ⟨by simp [sideAt,face₀],by simp [sideAt,face₁]⟩⟩
    · exact (xy rfl).elim
  · rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact (xy rfl).elim
    · exact ⟨1,Or.inr ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁]⟩⟩
    · exact ⟨0,Or.inr ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁,add_right_comm]⟩⟩
    · exact ⟨1,Or.inl ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁]⟩⟩
    · exact (xy rfl).elim
    · exact ⟨2,Or.inl ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁]⟩⟩
    · exact ⟨0,Or.inl ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁,add_right_comm]⟩⟩
    · exact ⟨2,Or.inr ⟨by simp [sideAt,sideShift,face₀],by simp [sideAt,sideShift,face₁]⟩⟩
    · exact (xy rfl).elim

def hue (a : Fin 4) : ZMod 2 := ![1,0,1,0] a
def whichBank (a : Fin 4) : Bool := decide (2≤a.val)
def arcOf (color : ZMod 2) (bank : Bool) : Fin 4 :=
  if color=1 then (if bank then 2 else 0) else (if bank then 3 else 1)

theorem arcOf_hue (a : Fin 4) : arcOf (hue a) (whichBank a)=a := by
  fin_cases a <;> rfl

/-- Labels on boundary half-edges with their verified local geometric
relationships; on an interior half-edge the tag is never used. -/
structure ArcLabels (V : Set Site) where
  tag : Edge V → Fin 4
  contact : Fin 4 → Set Site
  touches : ∀ e, exposedMid V e.val.1 → ∀ i : Bool,
    face e.val.1 i∈V → face e.val.1 i∈contact (tag e)
  tri_same : ∀ e f, triAt e.val=triAt f.val → exposedMid V e.val.1 → exposedMid V f.val.1 → tag e=tag f
  mid_same_hue : ∀ e f, e.val.1=f.val.1 → exposedMid V e.val.1 →
    hue (tag e)=hue (tag f) → tag e=tag f

namespace ArcLabels

variable {V : Set Site} (L : ArcLabels V)

theorem mixed_contact {e f : Edge V} {v : Vertex V} (he : (graph V).Incident v e)
    (hf : (graph V).Incident v f) (i j : Bool) (inside : face e.val.1 i∈V)
    (outside : face f.val.1 j∉V) : face e.val.1 i∈L.contact (L.tag f) := by
  cases h : v.val with
  | inr m =>
    have eq := ((incident_at_mid h).mp he).trans ((incident_at_mid h).mp hf).symm
    rw [eq] at inside ⊢
    exact L.touches f (exposed_of_outside f.property outside) i inside
  | inl t =>
    have ef := (incident_at_tri h).mp he
    have ff := (incident_at_tri h).mp hf
    have x := around_side t e.val.1.2 i
    have y := around_side t f.val.1.2 j
    rw [← ef,sideAt_triAt,ef] at x
    rw [← ff,sideAt_triAt,ff] at y
    have ne : face e.val.1 i ≠ face f.val.1 j := fun eq => outside (eq ▸ inside)
    obtain ⟨k,⟨l,r⟩|⟨l,r⟩⟩ := around_pair x y ne
    · let q : Edge V := half (Or.inl (l.symm ▸ inside)) t.2
      have out : face q.val.1 true∉V := by change face₁ (sideAt t k)∉V; rwa [r]
      have contact := L.touches q (exposed_of_outside q.property out) false (by change face₀ (sideAt t k)∈V; rwa [l])
      have same := L.tri_same q f ((triAt_sideAt t k).trans ff.symm)
        (exposed_of_outside q.property out) (exposed_of_outside f.property outside)
      change face₀ (sideAt t k)∈L.contact (L.tag q) at contact
      rwa [l,same] at contact
    · let q : Edge V := half (Or.inr (r.symm ▸ inside)) t.2
      have out : face q.val.1 false∉V := by change face₀ (sideAt t k)∉V; rwa [l]
      have contact := L.touches q (exposed_of_outside q.property out) true (by change face₁ (sideAt t k)∈V; rwa [r])
      have same := L.tri_same q f ((triAt_sideAt t k).trans ff.symm)
        (exposed_of_outside q.property out) (exposed_of_outside f.property outside)
      change face₁ (sideAt t k)∈L.contact (L.tag q) at contact
      rwa [r,same] at contact

def edgeHue (χ : V → ZMod 2) (e : Edge V) (b : Bool) : ZMod 2 :=
  if h : face e.val.1 b∈V then χ ⟨_,h⟩ else hue (L.tag e)

def bits (χ : V → ZMod 2) (e : Edge V) : ZMod 2 :=
  L.edgeHue χ e false+L.edgeHue χ e true

def chosen (χ : V → ZMod 2) (color : ZMod 2) (e : Edge V) : Bool :=
  if L.edgeHue χ e false=color then false else true

def region (χ : V → ZMod 2) (color : ZMod 2) : Set Site := Lane V (extColors χ) color

def shores (color : ZMod 2) (i : Bool) : Set Site := L.contact (arcOf color i)

def projected (χ : V → ZMod 2) (color : ZMod 2) (e : Edge V) : ShoreNode :=
  if face e.val.1 (L.chosen χ color e)∈V then .site (face e.val.1 (L.chosen χ color e))
  else .bank (whichBank (L.tag e))

theorem chosen_color {χ : V → ZMod 2} {color : ZMod 2} {e : Edge V} (on : L.bits χ e=1) :
    L.edgeHue χ e (L.chosen χ color e)=color := by
  by_cases a : L.edgeHue χ e false=color
  · simp [chosen,a]
  · have ne : L.edgeHue χ e true≠L.edgeHue χ e false := by
      intro eq
      rw [bits,eq,ZModModule.add_self] at on
      exact zero_ne_one on
    have b : L.edgeHue χ e true=color := by
      rcases HalfGraph.bit_cases color with z|z <;>
        rcases HalfGraph.bit_cases (L.edgeHue χ e false) with f|f <;>
        rcases HalfGraph.bit_cases (L.edgeHue χ e true) with t|t <;> simp_all
    simp [chosen,a,b]

theorem selected_projection_step {χ : V → ZMod 2} (color : ZMod 2) {e f : Edge V} {v : Vertex V}
    (he : (graph V).Incident v e) (hf : (graph V).Incident v f)
    (eOn : L.bits χ e=1) (fOn : L.bits χ f=1) :
    ShoreStep (region χ color) (L.shores color) (L.projected χ color e) (L.projected χ color f) := by
  let i := L.chosen χ color e
  let j := L.chosen χ color f
  have E := L.chosen_color (color := color) eOn
  have F := L.chosen_color (color := color) fOn
  change L.edgeHue χ e i=color at E
  change L.edgeHue χ f j=color at F
  unfold projected
  have openMem (g : Edge V) (b : Bool) (inside : face g.val.1 b∈V)
      (cl : L.edgeHue χ g b=color) : face g.val.1 b∈region χ color := by
    refine ⟨inside,?_⟩
    change extColors χ (face g.val.1 b)=color
    simpa [extColors,edgeHue,inside] using cl
  by_cases ei : face e.val.1 i∈V <;> by_cases fi : face f.val.1 j∈V
  · rw [ite_eq_left ei,ite_eq_left fi]
    rcases faces_step he hf i j with eq|adj
    · rw [eq]; exact ShoreStep.same _
    · exact ShoreStep.travel adj (openMem e i ei E) (openMem f j fi F)
  · rw [ite_eq_left ei,ite_eq_right fi]
    apply ShoreStep.leave
    · have tag : hue (L.tag f)=color := by simpa [edgeHue,fi] using F
      have eq : arcOf color (whichBank (L.tag f))=L.tag f := by rw [← tag,arcOf_hue]
      change face e.val.1 i∈L.contact (arcOf color (whichBank (L.tag f)))
      rw [eq]
      exact L.mixed_contact he hf i j ei fi
    · exact openMem e i ei E
  · rw [ite_eq_right ei,ite_eq_left fi]
    apply ShoreStep.land
    · have tag : hue (L.tag e)=color := by simpa [edgeHue,ei] using E
      have eq : arcOf color (whichBank (L.tag e))=L.tag e := by rw [← tag,arcOf_hue]
      change face f.val.1 j∈L.contact (arcOf color (whichBank (L.tag e)))
      rw [eq]
      exact L.mixed_contact hf he j i fi ei
    · exact openMem f j fi F
  · rw [ite_eq_right ei,ite_eq_right fi]
    have eh : hue (L.tag e)=color := by simpa [edgeHue,ei] using E
    have fh : hue (L.tag f)=color := by simpa [edgeHue,fi] using F
    have exposedE := exposed_of_outside e.property ei
    have same : L.tag e=L.tag f := by
      cases z : v.val with
      | inl t =>
        exact L.tri_same e f (((incident_at_tri z).mp he).trans ((incident_at_tri z).mp hf).symm)
          exposedE (exposed_of_outside f.property fi)
      | inr m =>
        exact L.mid_same_hue e f
          (((incident_at_mid z).mp he).trans ((incident_at_mid z).mp hf).symm) exposedE (eh.trans fh.symm)
    rw [same]
    exact ShoreStep.same _

theorem selected_projection_walk {χ : V → ZMod 2} (color : ZMod 2) {a b : Vertex V}
    (p : ((graph V).selected (L.bits χ)).Walk a b) {e f : Edge V}
    (he : (graph V).Incident a e) (hf : (graph V).Incident b f)
    (eOn : L.bits χ e=1) (fOn : L.bits χ f=1) :
    ReflTransGen (ShoreStep (region χ color) (L.shores color)) (L.projected χ color e)
      (L.projected χ color f) := by
  induction p generalizing e with
  | nil => exact ReflTransGen.single (L.selected_projection_step color he hf eOn fOn)
  | @cons a v b adj p ih =>
    obtain ⟨q,link,on⟩ := adj
    obtain ⟨near,far⟩ := (graph V).joins_incident link
    exact (ReflTransGen.single (L.selected_projection_step color he near eOn on)).trans (ih far hf on)

#print axioms mixed_contact
#print axioms selected_projection_walk

end ArcLabels
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
