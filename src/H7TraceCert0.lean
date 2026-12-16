import H7TraceCore
namespace H7Trace
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem cert_0_0_0YYYY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,78,14,106,110,42,74,10,107,30,94,62,0] 52 = true := by decide +kernel
theorem cert_0_0_0YYYNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,86,22,98,2,66,34,118,42,74,10,107,30,94,62,0] 50 = true := by decide +kernel
theorem cert_0_0_0YYYNNYY : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [38,6,35,2,34,39,42,74,10,107,30,94,62,0] 49 = true := by decide +kernel
theorem cert_0_0_0YYYNNYNY : visit ⟨true,0,0⟩ [46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [43,42,74,10,107,30,94,62,0] 49 = true := by decide +kernel
theorem cert_0_0_0YYYNNYNN : visit ⟨true,0,0⟩ [46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 44 = true := by decide +kernel
theorem cert_0_0_0YYYNNYN : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 44 = true := by exact visit_step cert_0_0_0YYYNNYNY cert_0_0_0YYYNNYNN
theorem cert_0_0_0YYYNNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 44 = true := by exact visit_step cert_0_0_0YYYNNYY cert_0_0_0YYYNNYN
theorem cert_0_0_0YYYNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 39 = true := by exact visit_forced (by decide +kernel) cert_0_0_0YYYNNY
theorem cert_0_0_0YYYN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 39 = true := by exact visit_step cert_0_0_0YYYNY cert_0_0_0YYYNN
theorem cert_0_0_0YYY : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0] 39 = true := by exact visit_step cert_0_0_0YYYY cert_0_0_0YYYN
theorem cert_0_0_0YYNYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,86,22,102,6,70,38,118,46,78,14,110,30,94,62,0] 50 = true := by decide +kernel
theorem cert_0_0_0YYNYNYY : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [6,38,39,46,78,14,110,30,94,62,0] 49 = true := by decide +kernel
theorem cert_0_0_0YYNYNYN : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,78,14,110,30,94,62,0] 44 = true := by decide +kernel
theorem cert_0_0_0YYNYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,78,14,110,30,94,62,0] 44 = true := by exact visit_step cert_0_0_0YYNYNYY cert_0_0_0YYNYNYN
theorem cert_0_0_0YYNYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,78,14,110,30,94,62,0] 39 = true := by exact visit_forced (by decide +kernel) cert_0_0_0YYNYNY
theorem cert_0_0_0YYNY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,78,14,110,30,94,62,0] 39 = true := by exact visit_step cert_0_0_0YYNYY cert_0_0_0YYNYN
theorem cert_0_0_0YYNNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,86,22,118,30,94,62,0] 37 = true := by decide +kernel
theorem cert_0_0_0YYNNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by decide +kernel
theorem cert_0_0_0YYNN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by exact visit_step cert_0_0_0YYNNY cert_0_0_0YYNNN
theorem cert_0_0_0YYN : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by exact visit_step cert_0_0_0YYNY cert_0_0_0YYNN
theorem cert_0_0_0YY : visit ⟨true,0,0⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0] 26 = true := by exact visit_step cert_0_0_0YYY cert_0_0_0YYN
theorem cert_0_0_0YNYYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,34,102,98,38,118,46,106,110,42,107,62,0] 50 = true := by decide +kernel
theorem cert_0_0_0YNYYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,14,30,46,106,110,42,107,62,0] 44 = true := by decide +kernel
theorem cert_0_0_0YNYYNNY : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [35,34,38,39,46,106,110,42,107,62,0] 44 = true := by decide +kernel
theorem cert_0_0_0YNYYNNN : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,106,110,42,107,62,0] 39 = true := by decide +kernel
theorem cert_0_0_0YNYYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,106,110,42,107,62,0] 39 = true := by exact visit_step cert_0_0_0YNYYNNY cert_0_0_0YNYYNNN
theorem cert_0_0_0YNYYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,106,110,42,107,62,0] 39 = true := by exact visit_step cert_0_0_0YNYYNY cert_0_0_0YNYYNN
theorem cert_0_0_0YNYY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,106,110,42,107,62,0] 39 = true := by exact visit_step cert_0_0_0YNYYY cert_0_0_0YNYYN
theorem cert_0_0_0YNYNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,98,34,118,42,107,62,0] 37 = true := by decide +kernel
theorem cert_0_0_0YNYNNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,30,42,107,62,0] 31 = true := by decide +kernel
theorem cert_0_0_0YNYNNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,107,62,0] 26 = true := by decide +kernel
theorem cert_0_0_0YNYNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,107,62,0] 26 = true := by exact visit_step cert_0_0_0YNYNNY cert_0_0_0YNYNNN
theorem cert_0_0_0YNYN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,107,62,0] 26 = true := by exact visit_step cert_0_0_0YNYNY cert_0_0_0YNYNN
theorem cert_0_0_0YNY : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,107,62,0] 26 = true := by exact visit_step cert_0_0_0YNYY cert_0_0_0YNYN
theorem cert_0_0_0YNNYYY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,6,22,30,54,102,38,118,46,110,62,0] 42 = true := by decide +kernel
theorem cert_0_0_0YNNYYN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,102,38,118,46,110,62,0] 37 = true := by decide +kernel
theorem cert_0_0_0YNNYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,102,38,118,46,110,62,0] 37 = true := by exact visit_step cert_0_0_0YNNYYY cert_0_0_0YNNYYN
theorem cert_0_0_0YNNYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,30,46,110,62,0] 31 = true := by decide +kernel
theorem cert_0_0_0YNNYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,110,62,0] 26 = true := by decide +kernel
theorem cert_0_0_0YNNYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,110,62,0] 26 = true := by exact visit_step cert_0_0_0YNNYNY cert_0_0_0YNNYNN
theorem cert_0_0_0YNNY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [46,110,62,0] 26 = true := by exact visit_step cert_0_0_0YNNYY cert_0_0_0YNNYN
theorem cert_0_0_0YNNNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [54,118,62,0] 24 = true := by decide +kernel
theorem cert_0_0_0YNNNNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,62,0] 18 = true := by decide +kernel
theorem cert_0_0_0YNNNNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by decide +kernel
theorem cert_0_0_0YNNNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_0_0_0YNNNNY cert_0_0_0YNNNNN
theorem cert_0_0_0YNNN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_0_0_0YNNNY cert_0_0_0YNNNN
theorem cert_0_0_0YNN : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_0_0_0YNNY cert_0_0_0YNNN
theorem cert_0_0_0YN : visit ⟨true,0,0⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_0_0_0YNY cert_0_0_0YNN
theorem cert_0_0_0Y : visit ⟨true,0,0⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0] 13 = true := by exact visit_step cert_0_0_0YY cert_0_0_0YN
theorem cert_0_0_0NYYYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [86,66,102,98,70,118,78,106,110,74,107,94,0] 50 = true := by decide +kernel
theorem cert_0_0_0NYYYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,14,30,78,106,110,74,107,94,0] 44 = true := by decide +kernel
theorem cert_0_0_0NYYYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,106,110,74,107,94,0] 39 = true := by decide +kernel
theorem cert_0_0_0NYYYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,106,110,74,107,94,0] 39 = true := by exact visit_step cert_0_0_0NYYYNY cert_0_0_0NYYYNN
theorem cert_0_0_0NYYY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,106,110,74,107,94,0] 39 = true := by exact visit_step cert_0_0_0NYYYY cert_0_0_0NYYYN
theorem cert_0_0_0NYYNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [86,98,66,118,74,107,94,0] 37 = true := by decide +kernel
theorem cert_0_0_0NYYNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [74,107,94,0] 26 = true := by decide +kernel
theorem cert_0_0_0NYYN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [74,107,94,0] 26 = true := by exact visit_step cert_0_0_0NYYNY cert_0_0_0NYYNN
theorem cert_0_0_0NYY : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [74,107,94,0] 26 = true := by exact visit_step cert_0_0_0NYYY cert_0_0_0NYYN
theorem cert_0_0_0NYNYYY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,6,22,30,86,102,70,118,78,110,94,0] 42 = true := by decide +kernel
theorem cert_0_0_0NYNYYN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [86,102,70,118,78,110,94,0] 37 = true := by decide +kernel
theorem cert_0_0_0NYNYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [86,102,70,118,78,110,94,0] 37 = true := by exact visit_step cert_0_0_0NYNYYY cert_0_0_0NYNYYN
theorem cert_0_0_0NYNYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,30,78,110,94,0] 31 = true := by decide +kernel
theorem cert_0_0_0NYNYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0] 26 = true := by decide +kernel
theorem cert_0_0_0NYNYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0] 26 = true := by exact visit_step cert_0_0_0NYNYNY cert_0_0_0NYNYNN
theorem cert_0_0_0NYNY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0] 26 = true := by exact visit_step cert_0_0_0NYNYY cert_0_0_0NYNYN
theorem cert_0_0_0NYNNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [86,118,94,0] 24 = true := by decide +kernel
theorem cert_0_0_0NYNNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by decide +kernel
theorem cert_0_0_0NYNN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_0_0_0NYNNY cert_0_0_0NYNNN
theorem cert_0_0_0NYN : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_0_0_0NYNY cert_0_0_0NYNN
theorem cert_0_0_0NY : visit ⟨true,0,0⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0] 13 = true := by exact visit_step cert_0_0_0NYY cert_0_0_0NYN
theorem cert_0_0_0NNYYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,98,118,106,110,107,0] 37 = true := by decide +kernel
theorem cert_0_0_0NNYYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,10,30,106,110,107,0] 31 = true := by decide +kernel
theorem cert_0_0_0NNYYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [106,110,107,0] 26 = true := by decide +kernel
theorem cert_0_0_0NNYYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [106,110,107,0] 26 = true := by exact visit_step cert_0_0_0NNYYNY cert_0_0_0NNYYNN
theorem cert_0_0_0NNYY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [106,110,107,0] 26 = true := by exact visit_step cert_0_0_0NNYYY cert_0_0_0NNYYN
theorem cert_0_0_0NNYNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [98,118,107,0] 24 = true := by decide +kernel
theorem cert_0_0_0NNYNNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,30,107,0] 18 = true := by decide +kernel
theorem cert_0_0_0NNYNNNY : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [35,39,107,0] 18 = true := by decide +kernel
theorem cert_0_0_0NNYNNNN : visit ⟨true,0,0⟩ [43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by decide +kernel
theorem cert_0_0_0NNYNNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by exact visit_step cert_0_0_0NNYNNNY cert_0_0_0NNYNNNN
theorem cert_0_0_0NNYNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by exact visit_step cert_0_0_0NNYNNY cert_0_0_0NNYNNN
theorem cert_0_0_0NNYN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by exact visit_step cert_0_0_0NNYNY cert_0_0_0NNYNN
theorem cert_0_0_0NNY : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [107,0] 13 = true := by exact visit_step cert_0_0_0NNYY cert_0_0_0NNYN
theorem cert_0_0_0NNNYYY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,22,6,30,102,118,110,0] 29 = true := by decide +kernel
theorem cert_0_0_0NNNYYN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,118,110,0] 24 = true := by decide +kernel
theorem cert_0_0_0NNNYY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [102,118,110,0] 24 = true := by exact visit_step cert_0_0_0NNNYYY cert_0_0_0NNNYYN
theorem cert_0_0_0NNNYNY : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [14,30,110,0] 18 = true := by decide +kernel
theorem cert_0_0_0NNNYNN : visit ⟨true,0,0⟩ [39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [110,0] 13 = true := by decide +kernel
theorem cert_0_0_0NNNYN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [110,0] 13 = true := by exact visit_step cert_0_0_0NNNYNY cert_0_0_0NNNYNN
theorem cert_0_0_0NNNY : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [110,0] 13 = true := by exact visit_step cert_0_0_0NNNYY cert_0_0_0NNNYN
theorem cert_0_0_0NNNNY : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [118,0] 11 = true := by decide +kernel
theorem cert_0_0_0NNNNN : visit ⟨true,0,0⟩ [30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by decide +kernel
theorem cert_0_0_0NNNN : visit ⟨true,0,0⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_0_0_0NNNNY cert_0_0_0NNNNN
theorem cert_0_0_0NNN : visit ⟨true,0,0⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_0_0_0NNNY cert_0_0_0NNNN
theorem cert_0_0_0NN : visit ⟨true,0,0⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_0_0_0NNY cert_0_0_0NNN
theorem cert_0_0_0N : visit ⟨true,0,0⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_0_0_0NY cert_0_0_0NN
theorem cert_0_0_0 : visit ⟨true,0,0⟩ [62,94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0] 0 = true := by exact visit_step cert_0_0_0Y cert_0_0_0N
#print axioms cert_0_0_0
theorem cert_0_16_0 : visit ⟨true,16,0⟩ [62,94,118,30,53,57,85,89,51,54,58,83,86,90] [16] 0 = true := by decide +kernel
#print axioms cert_0_16_0
theorem cert_0_32_0YYY : visit ⟨true,32,0⟩ [118,39,43,46,53,57,101,105,51,54,58,99,102,106] [46,106,110,42,107,62,32] 39 = true := by decide +kernel
theorem cert_0_32_0YYN : visit ⟨true,32,0⟩ [118,39,43,46,53,57,101,105,51,54,58,99,102,106] [42,107,62,32] 26 = true := by decide +kernel
theorem cert_0_32_0YY : visit ⟨true,32,0⟩ [110,118,39,43,46,53,57,101,105,51,54,58,99,102,106] [42,107,62,32] 26 = true := by exact visit_step cert_0_32_0YYY cert_0_32_0YYN
theorem cert_0_32_0YN : visit ⟨true,32,0⟩ [110,118,39,43,46,53,57,101,105,51,54,58,99,102,106] [62,32] 13 = true := by decide +kernel
theorem cert_0_32_0Y : visit ⟨true,32,0⟩ [107,110,118,39,43,46,53,57,101,105,51,54,58,99,102,106] [62,32] 13 = true := by exact visit_step cert_0_32_0YY cert_0_32_0YN
theorem cert_0_32_0N : visit ⟨true,32,0⟩ [107,110,118,39,43,46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by decide +kernel
theorem cert_0_32_0 : visit ⟨true,32,0⟩ [62,107,110,118,39,43,46,53,57,101,105,51,54,58,99,102,106] [32] 0 = true := by exact visit_step cert_0_32_0Y cert_0_32_0N
#print axioms cert_0_32_0
theorem cert_0_64_0YYY : visit ⟨true,64,0⟩ [118,71,75,78,85,89,101,105,83,86,90,99,102,106] [78,106,110,74,107,94,64] 39 = true := by decide +kernel
theorem cert_0_64_0YYN : visit ⟨true,64,0⟩ [118,71,75,78,85,89,101,105,83,86,90,99,102,106] [74,107,94,64] 26 = true := by decide +kernel
theorem cert_0_64_0YY : visit ⟨true,64,0⟩ [110,118,71,75,78,85,89,101,105,83,86,90,99,102,106] [74,107,94,64] 26 = true := by exact visit_step cert_0_64_0YYY cert_0_64_0YYN
theorem cert_0_64_0YN : visit ⟨true,64,0⟩ [110,118,71,75,78,85,89,101,105,83,86,90,99,102,106] [94,64] 13 = true := by decide +kernel
theorem cert_0_64_0Y : visit ⟨true,64,0⟩ [107,110,118,71,75,78,85,89,101,105,83,86,90,99,102,106] [94,64] 13 = true := by exact visit_step cert_0_64_0YY cert_0_64_0YN
theorem cert_0_64_0N : visit ⟨true,64,0⟩ [107,110,118,71,75,78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by decide +kernel
theorem cert_0_64_0 : visit ⟨true,64,0⟩ [94,107,110,118,71,75,78,85,89,101,105,83,86,90,99,102,106] [64] 0 = true := by exact visit_step cert_0_64_0Y cert_0_64_0N
#print axioms cert_0_64_0
theorem cert_0_0_4YYY : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0,4,14] 39 = true := by decide +kernel
theorem cert_0_0_4YYN : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0,4,14] 26 = true := by decide +kernel
theorem cert_0_0_4YY : visit ⟨true,0,4⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0,4,14] 26 = true := by exact visit_step cert_0_0_4YYY cert_0_0_4YYN
theorem cert_0_0_4YNY : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,42,107,62,0,4,14] 26 = true := by decide +kernel
theorem cert_0_0_4YNN : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,4,14] 13 = true := by decide +kernel
theorem cert_0_0_4YN : visit ⟨true,0,4⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,4,14] 13 = true := by exact visit_step cert_0_0_4YNY cert_0_0_4YNN
theorem cert_0_0_4Y : visit ⟨true,0,4⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,4,14] 13 = true := by exact visit_step cert_0_0_4YY cert_0_0_4YN
theorem cert_0_0_4NYY : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,74,107,94,0,4,14] 26 = true := by decide +kernel
theorem cert_0_0_4NYNY : visit ⟨true,0,4⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0,4,14] 26 = true := by decide +kernel
theorem cert_0_0_4NYNN : visit ⟨true,0,4⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,4,14] 13 = true := by decide +kernel
theorem cert_0_0_4NYN : visit ⟨true,0,4⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,4,14] 13 = true := by exact visit_step cert_0_0_4NYNY cert_0_0_4NYNN
theorem cert_0_0_4NY : visit ⟨true,0,4⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,4,14] 13 = true := by exact visit_step cert_0_0_4NYY cert_0_0_4NYN
theorem cert_0_0_4NN : visit ⟨true,0,4⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by decide +kernel
theorem cert_0_0_4N : visit ⟨true,0,4⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by exact visit_step cert_0_0_4NY cert_0_0_4NN
theorem cert_0_0_4 : visit ⟨true,0,4⟩ [62,94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,4,14] 0 = true := by exact visit_step cert_0_0_4Y cert_0_0_4N
#print axioms cert_0_0_4
theorem cert_0_0_8YYY : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [42,74,10,107,30,94,62,0,8,14] 39 = true := by decide +kernel
theorem cert_0_0_8YYN : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0,8,14] 26 = true := by decide +kernel
theorem cert_0_0_8YY : visit ⟨true,0,8⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [30,94,62,0,8,14] 26 = true := by exact visit_step cert_0_0_8YYY cert_0_0_8YYN
theorem cert_0_0_8YNY : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,42,107,62,0,8,14] 26 = true := by decide +kernel
theorem cert_0_0_8YNN : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,8,14] 13 = true := by decide +kernel
theorem cert_0_0_8YN : visit ⟨true,0,8⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,8,14] 13 = true := by exact visit_step cert_0_0_8YNY cert_0_0_8YNN
theorem cert_0_0_8Y : visit ⟨true,0,8⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [62,0,8,14] 13 = true := by exact visit_step cert_0_0_8YY cert_0_0_8YN
theorem cert_0_0_8NYY : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [10,74,107,94,0,8,14] 26 = true := by decide +kernel
theorem cert_0_0_8NYNY : visit ⟨true,0,8⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [78,110,94,0,8,14] 26 = true := by decide +kernel
theorem cert_0_0_8NYNN : visit ⟨true,0,8⟩ [118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,8,14] 13 = true := by decide +kernel
theorem cert_0_0_8NYN : visit ⟨true,0,8⟩ [110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,8,14] 13 = true := by exact visit_step cert_0_0_8NYNY cert_0_0_8NYNN
theorem cert_0_0_8NY : visit ⟨true,0,8⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [94,0,8,14] 13 = true := by exact visit_step cert_0_0_8NYY cert_0_0_8NYN
theorem cert_0_0_8NN : visit ⟨true,0,8⟩ [107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by decide +kernel
theorem cert_0_0_8N : visit ⟨true,0,8⟩ [94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by exact visit_step cert_0_0_8NY cert_0_0_8NN
theorem cert_0_0_8 : visit ⟨true,0,8⟩ [62,94,107,110,118,30,39,43,46,53,57,71,75,78,85,89,101,105,51,54,58,83,86,90,99,102,106] [0,8,14] 0 = true := by exact visit_step cert_0_0_8Y cert_0_0_8N
#print axioms cert_0_0_8
end H7Trace
