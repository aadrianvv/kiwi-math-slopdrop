import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.BaseSigned6_022
import KiwiLean.S0047.BaseSigned6_023
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1980 : CodeSupport 7 [16,4,2,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1981 : CodeSupport 7 [16,4,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0796 (by decide +kernel)
theorem bs7_1982 : CodeSupport 7 [16,4,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0797 (by decide +kernel)
theorem bs7_1983 : CodeSupport 7 [16,4,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0798 (by decide +kernel)
theorem bs7_1984 : CodeSupport 7 [16,4,4,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1985 : CodeSupport 7 [16,4,4,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0806 (by decide +kernel)
theorem bs7_1986 : CodeSupport 7 [16,5,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0814 (by decide +kernel)
theorem bs7_1987 : CodeSupport 7 [16,5,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0815 (by decide +kernel)
theorem bs7_1988 : CodeSupport 7 [16,6,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1989 : CodeSupport 7 [16,6,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0839 (by decide +kernel)
theorem bs7_1990 : CodeSupport 7 [16,7,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1991 : CodeSupport 7 [16,7,5] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0845 (by decide +kernel)
theorem bs7_1992 : CodeSupport 7 [16,8,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1993 : CodeSupport 7 [16,8,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0849 (by decide +kernel)
theorem bs7_1994 : CodeSupport 7 [16,11,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1995 : CodeSupport 7 [16,11,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0855 (by decide +kernel)
theorem bs7_1996 : CodeSupport 7 [17,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0691 (by decide +kernel)
theorem bs7_1997 : CodeSupport 7 [17,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0692 (by decide +kernel)
theorem bs7_1998 : CodeSupport 7 [17,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0749 (by decide +kernel)
theorem bs7_1999 : CodeSupport 7 [17,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0750 (by decide +kernel)
theorem bs7_2000 : CodeSupport 7 [17,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0787 (by decide +kernel)
theorem bs7_2001 : CodeSupport 7 [17,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0788 (by decide +kernel)
theorem bs7_2002 : CodeSupport 7 [17,3,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0789 (by decide +kernel)
theorem bs7_2003 : CodeSupport 7 [17,3,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0790 (by decide +kernel)
theorem bs7_2004 : CodeSupport 7 [17,3,2,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2005 : CodeSupport 7 [17,3,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0796 (by decide +kernel)
theorem bs7_2006 : CodeSupport 7 [17,3,3,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2007 : CodeSupport 7 [17,3,3,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0799 (by decide +kernel)
theorem bs7_2008 : CodeSupport 7 [17,3,3,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2009 : CodeSupport 7 [17,3,3,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0800 (by decide +kernel)
theorem bs7_2010 : CodeSupport 7 [17,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0814 (by decide +kernel)
theorem bs7_2011 : CodeSupport 7 [17,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0815 (by decide +kernel)
theorem bs7_2012 : CodeSupport 7 [17,4,4,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2013 : CodeSupport 7 [17,4,4,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0826 (by decide +kernel)
theorem bs7_2014 : CodeSupport 7 [17,5,2,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2015 : CodeSupport 7 [17,5,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0834 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
