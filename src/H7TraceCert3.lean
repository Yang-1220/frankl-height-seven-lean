import H7TraceCore
namespace H7Trace
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem cert_3_0_0 : visit ⟨false,0,0⟩ [30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by decide +kernel
#print axioms cert_3_0_0
theorem cert_3_1_0 : visit ⟨false,1,0⟩ [53,57,85,89,101,105,51,83,99] [1] 0 = true := by decide +kernel
#print axioms cert_3_1_0
theorem cert_3_2_0 : visit ⟨false,2,0⟩ [30,46,78,51,54,58,83,86,90,99,102,106] [2] 0 = true := by decide +kernel
#print axioms cert_3_2_0
theorem cert_3_4_0 : visit ⟨false,4,0⟩ [30,46,53,78,85,101,54,86,102] [4] 0 = true := by decide +kernel
#print axioms cert_3_4_0
theorem cert_3_5_0 : visit ⟨false,5,0⟩ [53,85,101] [5] 0 = true := by decide +kernel
#print axioms cert_3_5_0
theorem cert_3_6_0 : visit ⟨false,6,0⟩ [30,46,78,54,86,102] [6] 0 = true := by decide +kernel
#print axioms cert_3_6_0
theorem cert_3_8_0 : visit ⟨false,8,0⟩ [30,46,57,78,89,105,58,90,106] [8] 0 = true := by decide +kernel
#print axioms cert_3_8_0
theorem cert_3_9_0 : visit ⟨false,9,0⟩ [57,89,105] [9] 0 = true := by decide +kernel
#print axioms cert_3_9_0
theorem cert_3_10_0 : visit ⟨false,10,0⟩ [30,46,78,58,90,106] [10] 0 = true := by decide +kernel
#print axioms cert_3_10_0
theorem cert_3_16_0 : visit ⟨false,16,0⟩ [30,53,57,85,89,51,54,58,83,86,90] [16] 0 = true := by decide +kernel
#print axioms cert_3_16_0
theorem cert_3_17_0 : visit ⟨false,17,0⟩ [53,57,85,89,51,83] [17] 0 = true := by decide +kernel
#print axioms cert_3_17_0
theorem cert_3_18_0 : visit ⟨false,18,0⟩ [30,51,54,58,83,86,90] [18] 0 = true := by decide +kernel
#print axioms cert_3_18_0
theorem cert_3_20_0 : visit ⟨false,20,0⟩ [30,53,85,54,86] [20] 0 = true := by decide +kernel
#print axioms cert_3_20_0
theorem cert_3_24_0 : visit ⟨false,24,0⟩ [30,57,89,58,90] [24] 0 = true := by decide +kernel
#print axioms cert_3_24_0
theorem cert_3_32_0 : visit ⟨false,32,0⟩ [46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by decide +kernel
#print axioms cert_3_32_0
theorem cert_3_33_0 : visit ⟨false,33,0⟩ [53,57,101,105,51,99] [33] 0 = true := by decide +kernel
#print axioms cert_3_33_0
theorem cert_3_34_0 : visit ⟨false,34,0⟩ [46,51,54,58,99,102,106] [34] 0 = true := by decide +kernel
#print axioms cert_3_34_0
theorem cert_3_36_0 : visit ⟨false,36,0⟩ [46,53,101,54,102] [36] 0 = true := by decide +kernel
#print axioms cert_3_36_0
theorem cert_3_40_0 : visit ⟨false,40,0⟩ [46,57,105,58,106] [40] 0 = true := by decide +kernel
#print axioms cert_3_40_0
theorem cert_3_48_0 : visit ⟨false,48,0⟩ [53,57,51,54,58] [48] 0 = true := by decide +kernel
#print axioms cert_3_48_0
theorem cert_3_64_0 : visit ⟨false,64,0⟩ [78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by decide +kernel
#print axioms cert_3_64_0
theorem cert_3_65_0 : visit ⟨false,65,0⟩ [85,89,101,105,83,99] [65] 0 = true := by decide +kernel
#print axioms cert_3_65_0
theorem cert_3_66_0 : visit ⟨false,66,0⟩ [78,83,86,90,99,102,106] [66] 0 = true := by decide +kernel
#print axioms cert_3_66_0
theorem cert_3_68_0 : visit ⟨false,68,0⟩ [78,85,101,86,102] [68] 0 = true := by decide +kernel
#print axioms cert_3_68_0
theorem cert_3_72_0 : visit ⟨false,72,0⟩ [78,89,105,90,106] [72] 0 = true := by decide +kernel
#print axioms cert_3_72_0
theorem cert_3_80_0 : visit ⟨false,80,0⟩ [85,89,83,86,90] [80] 0 = true := by decide +kernel
#print axioms cert_3_80_0
theorem cert_3_96_0 : visit ⟨false,96,0⟩ [101,105,99,102,106] [96] 0 = true := by decide +kernel
#print axioms cert_3_96_0
end H7Trace
