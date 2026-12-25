import KiwiLean.R404.RingTruncatedContacts
import KiwiLean.R404.RingEndpointCharge
import KiwiLean.R398.Dec23CriticalColorReversal
/-! # Ordinary one-arm decay suffices for bounded witnesses, independently of our four banks
No estimate on the diameter of the domain, no regularity of its boundary, and no
factorization of the four-color event is used. **The observation is restricted**;
the artificial clipping boundary is NOT wired or marked. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398 KiwiLean.R398.Arm
def plainEscape (c:Site) (a b:ℕ) : Set Config :=
  {w|across (openSites w) (boxAround c a) (boxAround c b)ᶜ}
def BoxEscapeDecay : Prop :=
  ∀ ε:ℝ,0<ε → ∃K:ℕ,1≤K ∧ ∀ c a b,20≤a → K*a≤b →
    (siteLaw critical).real (plainEscape c a b)≤ε
theorem flip_open_set (w:Config) : openSites (flipColors w) = (openSites w)ᶜ := by
  ext u; change (!w u=true) ↔ ¬w u=true; cases w u <;> decide
theorem whole_panel_bounded (decay:BoxEscapeDecay) (meas:∀c a b,MeasurableSet (plainEscape c a b))
    {ep:ℝ} (pos:0<ep) : ∃ K:ℕ,1≤K ∧ ∀ (c:Site) (a b:ℕ),20≤a → K*(a+1)≤b →
      ∀(V C P Q S T:Set Site), C⊆boxAround c a → ∀ G:Set Config,
      |(siteLaw critical).real (G∩{w|plainContactPanel V (openSites w) C P Q S T}) -
       (siteLaw critical).real (G∩{w|plainContactPanel (V∩boxAround c b) (openSites w) C P Q S T})|<ep := by
  obtain ⟨K,hK,price⟩:=decay (ep/4) (by linarith)
  refine ⟨K,hK,?_⟩
  intro c a b large room V C P Q S T fit G
  let E:=plainEscape c (a+1) b
  have u : (siteLaw critical).real E≤ep/4 := price c _ b (large.trans (Nat.le_succ a)) room
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  have v : (siteLaw critical).real (flipColors ⁻¹' E)≤ep/4 :=
    (mp.measureReal_preimage (meas c (a+1) b).nullMeasurableSet).le.trans u
  have sum : (siteLaw critical).real (E ∪ flipColors ⁻¹' E)<ep :=
    (measureReal_union_le ..).trans_lt (by linarith only [u,v,pos])
  apply (conditioned_panel_error (siteLaw critical) (B:=E ∪ flipColors ⁻¹' E) ?_).trans_lt sum
  intro w safe
  have arm (O:Set Site) (h:shoulderEscape O C (boxAround c b)) :
      across O (boxAround c (a+1)) (boxAround c b)ᶜ := by
    obtain ⟨x,hx,y,hy,path⟩:=h
    exact ⟨x,shoulder_in_box fit hx,y,hy,path⟩
  apply truncate_plain_panel
  · exact fun h => safe (.inl (arm _ h))
  intro h
  apply safe; right
  change across (openSites (flipColors w)) _ _
  rw [flip_open_set]
  exact arm _ h
#print axioms whole_panel_bounded
end KiwiLean.R404.Triangular.RimRead
