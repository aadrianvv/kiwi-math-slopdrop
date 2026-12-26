import KiwiLean.R404.Dec26NestedIntegerBracket
import KiwiLean.R404.Dec26GenuineGrowingShoulder
import KiwiLean.R398.Dec23CriticalColorReversal
import KiwiLean.R404.TriangularArmTranslation
/-! Translate or globally flip the actual joint board-disagreement on
one configuration. Applies even when terminals lie on (different)
walls, without a common coupling between independent continuum laws. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open KiwiLean.R398.Arm (critical)
open scoped Classical
noncomputable section

def clash (D P Q E A B:Rect)(b:Bool):Set Config:=
 {ω|¬(SingleMove.linkRead D P Q b ω↔SingleMove.linkRead E A B b ω)}

theorem raw_port_measurable (D A B:Rect)(b:Bool):MeasurableSet {ω|SingleMove.linkRead D A B b ω}:=by
  let W:=fun ω:Config=>D.sites∩{z|ω z=b}
  change MeasurableSet {ω|across (W ω) A.sites B.sites}
  have eq:{ω|across (W ω) A.sites B.sites}=⋃i:A.sites×B.sites,{ω|Walk (W ω) i.1.val i.2.val}:=by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩=>⟨(⟨x,hx⟩,⟨y,hy⟩),w⟩,fun ⟨i,w⟩=>⟨_,i.1.2,_,i.2.2,w⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro i
  apply measurableSet_walk
  intro z
  by_cases hit:z∈D.sites
  · have same:{ω|z∈W ω}=(fun ω:Config=>ω z) ⁻¹' ({b}:Set Bool):=by
      ext w;simp only [W,mem_ofPred_eq,mem_inter_iff,hit,true_and,mem_preimage,mem_singleton_iff]
    exact same ▸ (measurableSet_singleton b).preimage (measurable_pi_apply z)
  simp [W,hit]

theorem clash_measurable (D P Q E A B:Rect)(b:Bool):MeasurableSet (clash D P Q E A B b):=by
  let F:=fun D P Q:Rect=>{ω|SingleMove.linkRead D P Q b ω}
  have eq:clash D P Q E A B b=(F D P Q\F E A B)∪(F E A B\F D P Q):=by
    ext ω
    simp only [clash,F,mem_ofPred_eq,mem_union,mem_sdiff]
    tauto
  rw [eq]
  exact ((raw_port_measurable D P Q b).diff (raw_port_measurable E A B b)).union
    ((raw_port_measurable E A B b).diff (raw_port_measurable D P Q b))

theorem moved_site (D:Rect)(u z:Site):u+z∈(movedBoard D u).sites↔z∈D.sites:=by
  dsimp only [Rect.sites,movedBoard,mem_ofPred_eq,Prod.fst_add,Prod.snd_add]
  omega

theorem moved_read (D P Q:Rect)(u:Site)(b:Bool)(ω:Config):
    SingleMove.linkRead (movedBoard D u) (movedBoard P u) (movedBoard Q u) b ω↔
      SingleMove.linkRead D P Q b (shiftConfig u ω):=by
  constructor
  · rintro ⟨x,xa,y,ya,w⟩
    have back (K:Rect){q:Site}(mem:q∈(movedBoard K u).sites):-u+q∈K.sites:=
      (moved_site K u (-u+q)).mp (by simpa only [add_neg_cancel_left] using mem)
    refine ⟨_,back P xa,_,back Q ya,w.add_left (-u) ?_⟩
    intro z h
    exact ⟨back D h.1,by simpa only [shiftConfig,mem_ofPred_eq,add_neg_cancel_left] using h.2⟩
  rintro ⟨x,xa,y,ya,w⟩
  exact ⟨_,(moved_site P u x).mpr xa,_,(moved_site Q u y).mpr ya,w.add_left u
    (fun z h=>⟨(moved_site D u z).mpr h.1,h.2⟩)⟩

theorem clash_shift_price (D P Q E A B:Rect)(u:Site)(b:Bool):
    (siteLaw critical).real (clash (movedBoard D u) (movedBoard P u) (movedBoard Q u)
      (movedBoard E u) (movedBoard A u) (movedBoard B u) b)=(siteLaw critical).real (clash D P Q E A B b):=by
  have eq:clash (movedBoard D u) (movedBoard P u) (movedBoard Q u)
      (movedBoard E u) (movedBoard A u) (movedBoard B u) b=shiftConfig u ⁻¹' clash D P Q E A B b:=by
    ext ω
    change (¬(_↔_))↔¬(_↔_)
    rw [moved_read,moved_read]
  rw [eq,(measurePreserving_shiftConfig critical _).measureReal_preimage (clash_measurable ..).nullMeasurableSet]

theorem clash_both_colours (D P Q E A B:Rect):
    (siteLaw critical).real (clash D P Q E A B true)=(siteLaw critical).real (clash D P Q E A B false):=by
  have col (D P Q:Rect)(ω:Config):SingleMove.linkRead D P Q false (flipColors ω)↔SingleMove.linkRead D P Q true ω:=by
    have fields:{z|flipColors ω z=false}={z|ω z=true}:=by
      ext z;cases h:ω z <;> simp [flipColors,h]
    unfold SingleMove.linkRead
    rw [fields]
  have eq:clash D P Q E A B true=flipColors ⁻¹' clash D P Q E A B false:=by
    ext ω
    exact not_congr ((iff_congr (col D P Q ω) (col E A B ω)).symm)
  have fair:MeasurePreserving flipColors (siteLaw critical) (siteLaw critical):=⟨measurable_flipColors,criticalLaw_map_flip⟩
  rw [eq,fair.measureReal_preimage (clash_measurable ..).nullMeasurableSet]

#print axioms moved_read
#print axioms clash_shift_price
#print axioms clash_both_colours
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
