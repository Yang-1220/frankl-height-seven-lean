import H7TraceCore
namespace H7Trace
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem cert_2_0_0YYY : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [38,70,6,103,30,94,62,0] 39 = true := by decide +kernel
theorem cert_2_0_0YYNY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 39 = true := by decide +kernel
theorem cert_2_0_0YYNN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by decide +kernel
theorem cert_2_0_0YYN : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by exact visit_step cert_2_0_0YYNY cert_2_0_0YYNN
theorem cert_2_0_0YY : visit ⟨true,0,0⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by exact visit_step cert_2_0_0YYY cert_2_0_0YYN
theorem cert_2_0_0YNYY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,99,34,107,38,103,62,0] 39 = true := by decide +kernel
theorem cert_2_0_0YNYNY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,102,110,38,103,62,0] 39 = true := by decide +kernel
theorem cert_2_0_0YNYNN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [38,103,62,0] 26 = true := by decide +kernel
theorem cert_2_0_0YNYN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [38,103,62,0] 26 = true := by exact visit_step cert_2_0_0YNYNY cert_2_0_0YNYNN
theorem cert_2_0_0YNY : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [38,103,62,0] 26 = true := by exact visit_step cert_2_0_0YNYY cert_2_0_0YNYN
theorem cert_2_0_0YNNY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,107,62,0] 26 = true := by decide +kernel
theorem cert_2_0_0YNNNY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,110,62,0] 26 = true := by decide +kernel
theorem cert_2_0_0YNNNN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by decide +kernel
theorem cert_2_0_0YNNN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_2_0_0YNNNY cert_2_0_0YNNNN
theorem cert_2_0_0YNN : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_2_0_0YNNY cert_2_0_0YNNN
theorem cert_2_0_0YN : visit ⟨true,0,0⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_2_0_0YNY cert_2_0_0YNN
theorem cert_2_0_0Y : visit ⟨true,0,0⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_2_0_0YY cert_2_0_0YN
theorem cert_2_0_0NYYY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [74,99,66,107,70,103,94,0] 39 = true := by decide +kernel
theorem cert_2_0_0NYYNY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,102,110,70,103,94,0] 39 = true := by decide +kernel
theorem cert_2_0_0NYYNN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [70,103,94,0] 26 = true := by decide +kernel
theorem cert_2_0_0NYYN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [70,103,94,0] 26 = true := by exact visit_step cert_2_0_0NYYNY cert_2_0_0NYYNN
theorem cert_2_0_0NYY : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [70,103,94,0] 26 = true := by exact visit_step cert_2_0_0NYYY cert_2_0_0NYYN
theorem cert_2_0_0NYNY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [74,107,94,0] 26 = true := by decide +kernel
theorem cert_2_0_0NYNNY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0] 26 = true := by decide +kernel
theorem cert_2_0_0NYNNN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by decide +kernel
theorem cert_2_0_0NYNN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_2_0_0NYNNY cert_2_0_0NYNNN
theorem cert_2_0_0NYN : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_2_0_0NYNY cert_2_0_0NYNN
theorem cert_2_0_0NY : visit ⟨true,0,0⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_2_0_0NYY cert_2_0_0NYN
theorem cert_2_0_0NNYYY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,106,98,110,99,107,103,0] 39 = true := by decide +kernel
theorem cert_2_0_0NNYYN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [99,107,103,0] 26 = true := by decide +kernel
theorem cert_2_0_0NNYY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [99,107,103,0] 26 = true := by exact visit_step cert_2_0_0NNYYY cert_2_0_0NNYYN
theorem cert_2_0_0NNYNYY : visit ⟨true,0,0⟩ [30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [118,102,110,103,0] 37 = true := by decide +kernel
theorem cert_2_0_0NNYNYN : visit ⟨true,0,0⟩ [30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,110,103,0] 26 = true := by decide +kernel
theorem cert_2_0_0NNYNY : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,110,103,0] 26 = true := by exact visit_step cert_2_0_0NNYNYY cert_2_0_0NNYNYN
theorem cert_2_0_0NNYNN : visit ⟨true,0,0⟩ [118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [103,0] 13 = true := by decide +kernel
theorem cert_2_0_0NNYN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [103,0] 13 = true := by exact visit_step cert_2_0_0NNYNY cert_2_0_0NNYNN
theorem cert_2_0_0NNY : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [103,0] 13 = true := by exact visit_step cert_2_0_0NNYY cert_2_0_0NNYN
theorem cert_2_0_0NNNY : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by decide +kernel
theorem cert_2_0_0NNNN : visit ⟨true,0,0⟩ [110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by decide +kernel
theorem cert_2_0_0NNN : visit ⟨true,0,0⟩ [107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_2_0_0NNNY cert_2_0_0NNNN
theorem cert_2_0_0NN : visit ⟨true,0,0⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_2_0_0NNY cert_2_0_0NNN
theorem cert_2_0_0N : visit ⟨true,0,0⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_2_0_0NY cert_2_0_0NN
theorem cert_2_0_0 : visit ⟨true,0,0⟩ [62,94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_2_0_0Y cert_2_0_0N
#print axioms cert_2_0_0
theorem cert_2_16_0 : visit ⟨true,16,0⟩ [62,94,118,30,53,57,85,89,51,54,58,83,86,90] [16] 0 = true := by decide +kernel
#print axioms cert_2_16_0
theorem cert_2_32_0YY : visit ⟨true,32,0⟩ [107,110,118,46,53,57,101,105,51,54,58,99,102,106] [38,103,62,32] 26 = true := by decide +kernel
theorem cert_2_32_0YN : visit ⟨true,32,0⟩ [107,110,118,46,53,57,101,105,51,54,58,99,102,106] [62,32] 13 = true := by decide +kernel
theorem cert_2_32_0Y : visit ⟨true,32,0⟩ [103,107,110,118,46,53,57,101,105,51,54,58,99,102,106] [62,32] 13 = true := by exact visit_step cert_2_32_0YY cert_2_32_0YN
theorem cert_2_32_0NY : visit ⟨true,32,0⟩ [107,110,118,46,53,57,101,105,51,54,58,99,102,106] [103,32] 13 = true := by decide +kernel
theorem cert_2_32_0NN : visit ⟨true,32,0⟩ [107,110,118,46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by decide +kernel
theorem cert_2_32_0N : visit ⟨true,32,0⟩ [103,107,110,118,46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by exact visit_step cert_2_32_0NY cert_2_32_0NN
theorem cert_2_32_0 : visit ⟨true,32,0⟩ [62,103,107,110,118,46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by exact visit_step cert_2_32_0Y cert_2_32_0N
#print axioms cert_2_32_0
theorem cert_2_64_0YY : visit ⟨true,64,0⟩ [107,110,118,78,85,89,101,105,83,86,90,99,102,106] [70,103,94,64] 26 = true := by decide +kernel
theorem cert_2_64_0YN : visit ⟨true,64,0⟩ [107,110,118,78,85,89,101,105,83,86,90,99,102,106] [94,64] 13 = true := by decide +kernel
theorem cert_2_64_0Y : visit ⟨true,64,0⟩ [103,107,110,118,78,85,89,101,105,83,86,90,99,102,106] [94,64] 13 = true := by exact visit_step cert_2_64_0YY cert_2_64_0YN
theorem cert_2_64_0NY : visit ⟨true,64,0⟩ [107,110,118,78,85,89,101,105,83,86,90,99,102,106] [103,64] 13 = true := by decide +kernel
theorem cert_2_64_0NN : visit ⟨true,64,0⟩ [107,110,118,78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by decide +kernel
theorem cert_2_64_0N : visit ⟨true,64,0⟩ [103,107,110,118,78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by exact visit_step cert_2_64_0NY cert_2_64_0NN
theorem cert_2_64_0 : visit ⟨true,64,0⟩ [94,103,107,110,118,78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by exact visit_step cert_2_64_0Y cert_2_64_0N
#print axioms cert_2_64_0
theorem cert_2_0_4YY : visit ⟨true,0,4⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0,4,14] 26 = true := by decide +kernel
theorem cert_2_0_4YN : visit ⟨true,0,4⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,4,14] 13 = true := by decide +kernel
theorem cert_2_0_4Y : visit ⟨true,0,4⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,4,14] 13 = true := by exact visit_step cert_2_0_4YY cert_2_0_4YN
theorem cert_2_0_4NY : visit ⟨true,0,4⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,4,14] 13 = true := by decide +kernel
theorem cert_2_0_4NN : visit ⟨true,0,4⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by decide +kernel
theorem cert_2_0_4N : visit ⟨true,0,4⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by exact visit_step cert_2_0_4NY cert_2_0_4NN
theorem cert_2_0_4 : visit ⟨true,0,4⟩ [62,94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by exact visit_step cert_2_0_4Y cert_2_0_4N
#print axioms cert_2_0_4
theorem cert_2_0_8Y : visit ⟨true,0,8⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,8,14] 13 = true := by decide +kernel
theorem cert_2_0_8NY : visit ⟨true,0,8⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,8,14] 13 = true := by decide +kernel
theorem cert_2_0_8NN : visit ⟨true,0,8⟩ [103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by decide +kernel
theorem cert_2_0_8N : visit ⟨true,0,8⟩ [94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by exact visit_step cert_2_0_8NY cert_2_0_8NN
theorem cert_2_0_8 : visit ⟨true,0,8⟩ [62,94,103,107,110,118,30,46,53,57,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by exact visit_step cert_2_0_8Y cert_2_0_8N
#print axioms cert_2_0_8
end H7Trace
