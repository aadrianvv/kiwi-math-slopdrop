import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_5_0 : slabCounts 5 0 64 = (0,0) := by decide +kernel
theorem slab_5_64 : slabCounts 5 64 64 = (0,0) := by decide +kernel
theorem slab_5_128 : slabCounts 5 128 64 = (0,0) := by decide +kernel
theorem slab_5_192 : slabCounts 5 192 64 = (0,0) := by decide +kernel
theorem slab_5_256 : slabCounts 5 256 64 = (0,0) := by decide +kernel
theorem slab_5_320 : slabCounts 5 320 64 = (22,0) := by decide +kernel
theorem slab_5_384 : slabCounts 5 384 64 = (26,0) := by decide +kernel
theorem slab_5_448 : slabCounts 5 448 64 = (11,0) := by decide +kernel
theorem slab_5_512 : slabCounts 5 512 64 = (11,0) := by decide +kernel
theorem slab_5_576 : slabCounts 5 576 64 = (30,0) := by decide +kernel
end KiwiLean.AuditD7
