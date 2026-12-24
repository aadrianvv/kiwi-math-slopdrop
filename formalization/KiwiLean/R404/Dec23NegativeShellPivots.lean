import KiwiLean.R404.Dec23ShellScaleInventory
import KiwiLean.R398.Dec23CriticalColorReversal
/-! An actual arm destruction by opening a site is a balanced *creation*
after reflection of the real configuration. The two closed paths must die:
the successful open packing cannot have been destroyed by opening. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal KiwiLean.R398
open scoped Classical
def negShellFlag (k:ℕ)(c:Site)(r T:ℕ)(x:Site):Set Config:=
  {w|shellArms k (update w x false) c r T ∧ ¬shellArms k (update w x true) c r T}

theorem flip_set_update (w:Config)(x:Site)(b:Bool):flipColors (update w x b)=update (flipColors w) x (!b):=by
  funext y
  by_cases eq:y=x
  · subst y;simp [flipColors]
  · simp [flipColors,Function.update_of_ne eq]

theorem flip_twice (w:Config):flipColors (flipColors w)=w:=by
  funext y;simp [flipColors]

def monoRoutes (k:ℕ)(w:Config)(c:Site)(r T:ℕ):Prop:=
  routes k c r T (openSites w∩(boxAround c (r-1))ᶜ)

theorem split_shell_colors {k r T:ℕ}{c:Site}{w:Config}:
    shellArms k w c r T ↔ monoRoutes k w c r T ∧ monoRoutes 2 (flipColors w) c r T:=by
  have E:openSites (flipColors w)={y|w y=false}:=by ext y;simp [openSites,flipColors]
  unfold monoRoutes
  rw [E,shell_iff_routes]
  exact and_congr_right (fun _=>⟨fun B=>routes_of_bundle B.some,bundle_of_routes⟩)

theorem restrict_routes {k j r T:ℕ}{c:Site}{w:Config}(jk:j≤k)(h:monoRoutes k w c r T):monoRoutes j w c r T:=by
  let f:Fin j→Fin k:=fun i=>i.castLE jk
  exact routes_of_bundle (bundleSelect (bundle_of_routes h).some f (fun _ _ e=>Fin.ext (congrArg (fun z:Fin k=>z.val) e)))

theorem opening_preserves_routes {k r T:ℕ}{c x:Site}{w:Config}(h:monoRoutes k (update w x false) c r T):
    monoRoutes k (update w x true) c r T:=by
  obtain ⟨B⟩:=bundle_of_routes h
  apply routes_of_bundle
  refine {B with colored:=?_}
  intro i y hy
  have e:=B.colored i hy
  refine ⟨⟨?_,e.1.2⟩,e.2⟩
  by_cases eq:y=x
  · subst y;simp [openSites]
  · simpa only [openSites,mem_ofPred_eq,Function.update_of_ne eq] using e.1.1

theorem negative_flag_is_reflected_balanced {k r T:ℕ}(hk:2≤k)(c x:Site):
    negShellFlag k c r T x ⊆ flipColors ⁻¹' shellTimeFlag 2 c r T x:=by
  rintro w ⟨yes,no⟩
  obtain ⟨white,black⟩:=split_shell_colors.mp yes
  have survive:=opening_preserves_routes white
  have died:¬monoRoutes 2 (flipColors (update w x true)) c r T:=
    fun b=>no (split_shell_colors.mpr ⟨survive,b⟩)
  have both:shellArms 2 (flipColors (update w x false)) c r T:=by
    apply split_shell_colors.mpr
    rw [flip_twice]
    exact ⟨black,restrict_routes hk white⟩
  have miss:¬shellArms 2 (flipColors (update w x true)) c r T:=
    fun t=>died (split_shell_colors.mp t).1
  change shellArms 2 (update (flipColors w) x true) c r T ∧ ¬shellArms 2 (update (flipColors w) x false) c r T
  simpa only [flip_set_update,Bool.not_false,Bool.not_true] using And.intro both miss

#print axioms split_shell_colors
#print axioms negative_flag_is_reflected_balanced
end KiwiLean.R404.Triangular.ArmMenger
