import KiwiLean.R412.SearchMetadataImageKeys
import KiwiLean.R412.SearchMetadataHeaders
import KiwiLean.R412.SearchMetadataHostShelf
/-! Typed physical metadata, with no row-generation witness or LP compile dependency. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
structure PageMeta (z:SerialCell h (Fin n)) (scr:z.2.key.Script) where
  I : Type
  C : Type
  tile:HostTile H (⟨z.2.key,scr⟩:ShelfKey h)
  img:Snapshot z.2.key I C tile.place scr n
  head:Headers
  keys:img.Keys
  origin:Fin n
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
