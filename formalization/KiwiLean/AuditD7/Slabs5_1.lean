import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_5_640 : slabCounts 5 640 64 = (18,0) := by decide +kernel
theorem slab_5_704 : slabCounts 5 704 64 = (17,0) := by decide +kernel
theorem slab_5_768 : slabCounts 5 768 64 = (13,0) := by decide +kernel
theorem slab_5_832 : slabCounts 5 832 64 = (8,0) := by decide +kernel
theorem slab_5_896 : slabCounts 5 896 64 = (23,0) := by decide +kernel
theorem slab_5_960 : slabCounts 5 960 64 = (32,0) := by decide +kernel
theorem slab_5_1024 : slabCounts 5 1024 64 = (39,0) := by decide +kernel
theorem slab_5_1088 : slabCounts 5 1088 64 = (37,0) := by decide +kernel
theorem slab_5_1152 : slabCounts 5 1152 64 = (39,0) := by decide +kernel
theorem slab_5_1216 : slabCounts 5 1216 64 = (50,0) := by decide +kernel
end KiwiLean.AuditD7
