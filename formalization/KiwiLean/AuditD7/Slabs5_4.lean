import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_5_2560 : slabCounts 5 2560 64 = (30,30) := by decide +kernel
theorem slab_5_2624 : slabCounts 5 2624 64 = (46,46) := by decide +kernel
theorem slab_5_2688 : slabCounts 5 2688 64 = (16,16) := by decide +kernel
theorem slab_5_2752 : slabCounts 5 2752 64 = (20,20) := by decide +kernel
theorem slab_5_2816 : slabCounts 5 2816 64 = (40,40) := by decide +kernel
theorem slab_5_2880 : slabCounts 5 2880 64 = (32,32) := by decide +kernel
theorem slab_5_2944 : slabCounts 5 2944 59 = (0,0) := by decide +kernel
end KiwiLean.AuditD7
