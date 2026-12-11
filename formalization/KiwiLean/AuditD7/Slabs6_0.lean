import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_6_0 : slabCounts 6 0 64 = (0,0) := by decide +kernel
theorem slab_6_64 : slabCounts 6 64 64 = (0,0) := by decide +kernel
theorem slab_6_128 : slabCounts 6 128 64 = (0,0) := by decide +kernel
theorem slab_6_192 : slabCounts 6 192 64 = (0,0) := by decide +kernel
theorem slab_6_256 : slabCounts 6 256 64 = (0,0) := by decide +kernel
theorem slab_6_320 : slabCounts 6 320 64 = (0,0) := by decide +kernel
theorem slab_6_384 : slabCounts 6 384 64 = (0,0) := by decide +kernel
theorem slab_6_448 : slabCounts 6 448 64 = (0,0) := by decide +kernel
theorem slab_6_512 : slabCounts 6 512 64 = (0,0) := by decide +kernel
theorem slab_6_576 : slabCounts 6 576 64 = (0,0) := by decide +kernel
end KiwiLean.AuditD7
