import KiwiLean.S0047.BaseGeo9Part020
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned8_000
import KiwiLean.S0047.BaseSigned8_001
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_2833 : Supported 7 bb9_2833 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0186 | false=>bs7_0187)⟩⟩
theorem sbb9_2841 : Supported 7 bb9_2841 := (fun | true=>bs7_0016 | false=>bs7_0017)
theorem sbb9_2844 : Supported 7 bb9_2844 := True.intro
theorem sbb9_2846 : Supported 7 bb9_2846 := True.intro
theorem sbb9_2849 : Supported 7 bb9_2849 := ⟨(fun | true=>bs8_0018 | false=>bs8_0019),(fun | true=>bs7_0012 | false=>bs7_0013)⟩
theorem sbb9_2852 : Supported 7 bb9_2852 := ⟨⟨(fun | true=>bs8_0020 | false=>bs8_0021),(fun | true=>bs8_0022 | false=>bs8_0023)⟩,(fun | true=>bs8_0022 | false=>bs8_0023)⟩
theorem sbb9_2859 : Supported 7 bb9_2859 := ⟨(fun | true=>bs8_0054 | false=>bs8_0055),⟨(fun | true=>bs8_0056 | false=>bs8_0057),(fun | true=>bs8_0058 | false=>bs8_0059)⟩⟩
theorem sbb9_2864 : Supported 7 bb9_2864 := ⟨(fun | true=>bs7_0012 | false=>bs7_0013),(fun | true=>bs7_0014 | false=>bs7_0015)⟩
theorem sbb9_2867 : Supported 7 bb9_2867 := ⟨⟨(fun | true=>bs8_0056 | false=>bs8_0057),(fun | true=>bs7_0038 | false=>bs7_0039)⟩,(fun | true=>bs7_0038 | false=>bs7_0039)⟩
theorem sbb9_2874 : Supported 7 bb9_2874 := True.intro
theorem sbb9_2877 : Supported 7 bb9_2877 := True.intro
theorem sbb9_2879 : Supported 7 bb9_2879 := True.intro
theorem sbb9_2880 : Supported 7 bb9_2880 := ⟨⟨(fun | true=>bs7_0012 | false=>bs7_0013),(fun | true=>bs7_0014 | false=>bs7_0015)⟩,(fun | true=>bs7_0038 | false=>bs7_0039)⟩
theorem sbb9_2885 : Supported 7 bb9_2885 := ⟨⟨True.intro,(fun | true=>bs7_0012 | false=>bs7_0013)⟩,True.intro⟩
theorem sbb9_2891 : Supported 7 bb9_2891 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0012 | false=>bs7_0013)⟩⟩
theorem sbb9_2896 : Supported 7 bb9_2896 := True.intro
theorem sbb9_2899 : Supported 7 bb9_2899 := True.intro
theorem sbb9_2902 : Supported 7 bb9_2902 := True.intro
theorem sbb9_2906 : Supported 7 bb9_2906 := ⟨(fun | true=>bs8_0024 | false=>bs8_0025),⟨(fun | true=>bs8_0060 | false=>bs8_0061),(fun | true=>bs7_0018 | false=>bs7_0019)⟩⟩
theorem sbb9_2911 : Supported 7 bb9_2911 := ⟨(fun | true=>bs8_0026 | false=>bs8_0027),⟨(fun | true=>bs8_0062 | false=>bs8_0063),(fun | true=>bs7_0020 | false=>bs7_0021)⟩⟩
theorem sbb9_2917 : Supported 7 bb9_2917 := ⟨(fun | true=>bs8_0060 | false=>bs8_0061),(fun | true=>bs7_0018 | false=>bs7_0019)⟩
theorem sbb9_2920 : Supported 7 bb9_2920 := ⟨(fun | true=>bs8_0062 | false=>bs8_0063),(fun | true=>bs7_0020 | false=>bs7_0021)⟩
theorem sbb9_2923 : Supported 7 bb9_2923 := ⟨⟨(fun | true=>bs8_0062 | false=>bs8_0063),(fun | true=>bs7_0020 | false=>bs7_0021)⟩,(fun | true=>bs7_0020 | false=>bs7_0021)⟩
theorem sbb9_2930 : Supported 7 bb9_2930 := True.intro
theorem sbb9_2932 : Supported 7 bb9_2932 := True.intro
theorem sbb9_2934 : Supported 7 bb9_2934 := ⟨(fun | true=>bs8_0028 | false=>bs8_0029),⟨(fun | true=>bs8_0030 | false=>bs8_0031),(fun | true=>bs8_0032 | false=>bs8_0033)⟩⟩
theorem sbb9_2939 : Supported 7 bb9_2939 := (fun | true=>bs8_0030 | false=>bs8_0031)
theorem sbb9_2942 : Supported 7 bb9_2942 := True.intro
theorem sbb9_2944 : Supported 7 bb9_2944 := True.intro
theorem sbb9_2945 : Supported 7 bb9_2945 := ⟨⟨(fun | true=>bs8_0064 | false=>bs8_0065),(fun | true=>bs8_0066 | false=>bs8_0067)⟩,(fun | true=>bs7_0022 | false=>bs7_0023)⟩
theorem sbb9_2951 : Supported 7 bb9_2951 := True.intro
theorem sbb9_2952 : Supported 7 bb9_2952 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0022 | false=>bs7_0023)⟩⟩
theorem sbb9_2960 : Supported 7 bb9_2960 := True.intro
theorem sbb9_2962 : Supported 7 bb9_2962 := True.intro
theorem sbb9_2964 : Supported 7 bb9_2964 := ⟨⟨(fun | true=>bs7_0018 | false=>bs7_0019),(fun | true=>bs7_0020 | false=>bs7_0021)⟩,(fun | true=>bs7_0020 | false=>bs7_0021)⟩
theorem sbb9_2969 : Supported 7 bb9_2969 := (fun | true=>bs7_0020 | false=>bs7_0021)

end
end KiwiLean.S0047.BaseCert
