module

public import KUnitProphet.IID.Certificate

/-! # Kernel evaluation of the two-choice coverage grid -/

public section

namespace KUnitProphet.IID

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group2 : batch 2 20 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group22 : batch 22 10 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group32 : batch 32 8 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group40 : batch 40 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group47 : batch 47 6 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group53 : batch 53 6 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group59 : batch 59 5 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group64 : batch 64 5 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group69 : batch 69 5 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group74 : batch 74 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group78 : batch 78 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group82 : batch 82 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group86 : batch 86 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group90 : batch 90 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group94 : batch 94 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group97 : batch 97 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group100 : batch 100 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group103 : batch 103 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group106 : batch 106 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group109 : batch 109 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group112 : batch 112 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group115 : batch 115 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group118 : batch 118 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group121 : batch 121 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group124 : batch 124 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group127 : batch 127 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group130 : batch 130 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group133 : batch 133 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group136 : batch 136 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group139 : batch 139 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group142 : batch 142 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group145 : batch 145 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group148 : batch 148 2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem group150 : batch 150 1 = true := by decide +kernel

theorem verified : batch 2 20 = true ∧
    batch 22 10 = true ∧
    batch 32 8 = true ∧
    batch 40 7 = true ∧
    batch 47 6 = true ∧
    batch 53 6 = true ∧
    batch 59 5 = true ∧
    batch 64 5 = true ∧
    batch 69 5 = true ∧
    batch 74 4 = true ∧
    batch 78 4 = true ∧
    batch 82 4 = true ∧
    batch 86 4 = true ∧
    batch 90 4 = true ∧
    batch 94 3 = true ∧
    batch 97 3 = true ∧
    batch 100 3 = true ∧
    batch 103 3 = true ∧
    batch 106 3 = true ∧
    batch 109 3 = true ∧
    batch 112 3 = true ∧
    batch 115 3 = true ∧
    batch 118 3 = true ∧
    batch 121 3 = true ∧
    batch 124 3 = true ∧
    batch 127 3 = true ∧
    batch 130 3 = true ∧
    batch 133 3 = true ∧
    batch 136 3 = true ∧
    batch 139 3 = true ∧
    batch 142 3 = true ∧
    batch 145 3 = true ∧
    batch 148 2 = true ∧
    batch 150 1 = true := by
  exact ⟨group2,
    group22,
    group32,
    group40,
    group47,
    group53,
    group59,
    group64,
    group69,
    group74,
    group78,
    group82,
    group86,
    group90,
    group94,
    group97,
    group100,
    group103,
    group106,
    group109,
    group112,
    group115,
    group118,
    group121,
    group124,
    group127,
    group130,
    group133,
    group136,
    group139,
    group142,
    group145,
    group148,
    group150⟩

end KUnitProphet.IID
