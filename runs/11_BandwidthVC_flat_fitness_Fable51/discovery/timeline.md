# All 72 pipeline attempts

Rounds are zero-based as in the log filenames. The paper figure numbers them from 1.
`ACCEPTED` means the historical pipeline accepted this attempt; prose stages are not Lean proofs.
The outcome agrees with the log header and the historical `complete` field in every row.

| Round (figure) | Stage | Outcome | Correction | Event | Evidence |
|---:|---|---|---:|---|---|
| 0 (1) | 0: DesignLock | ACCEPTED | 0 |  | [full log](logs/r0_c0_pass.txt) · [response](logs/r0_c0_pass.txt#L752) |
| 1 (2) | 1: ConstructAlgorithmComponents | REJECTED | 0 |  | [full log](logs/r1_c0_fail.txt) · [response](logs/r1_c0_fail.txt#L686) |
| 2 (3) | 1: ConstructAlgorithmComponents | ACCEPTED | 1 |  | [full log](logs/r2_c1_pass.txt) · [response](logs/r2_c1_pass.txt#L848) |
| 3 (4) | 1c: StepMeasurability | ACCEPTED | 0 |  | [full log](logs/r3_c0_pass.txt) · [response](logs/r3_c0_pass.txt#L735) |
| 4 (5) | 2: Completeness1 | REJECTED | 0 |  | [full log](logs/r4_c0_fail.txt) · [response](logs/r4_c0_fail.txt#L769) |
| 5 (6) | 2: Completeness1 | ACCEPTED | 1 |  | [full log](logs/r5_c1_pass.txt) · [response](logs/r5_c1_pass.txt#L857) |
| 6 (7) | 3: NonAbsorbing | ACCEPTED | 0 |  | [full log](logs/r6_c0_pass.txt) · [response](logs/r6_c0_pass.txt#L778) |
| 7 (8) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r7_c0_pass.txt) · [response](logs/r7_c0_pass.txt#L878) |
| 8 (9) | 5: Adaptiveness | REJECTED | 0 | `pass=true`, `complete=false` | [full log](logs/r8_c0_fail.txt) · [response](logs/r8_c0_fail.txt#L935) |
| 9 (10) | 5: Adaptiveness | REJECTED | 1 | `pass=true`, `complete=false` | [full log](logs/r9_c1_fail.txt) · [response](logs/r9_c1_fail.txt#L961) |
| 10 (11) | 5: Adaptiveness | REJECTED | 2 | Backtrack to 4; `pass=true`, `complete=false` | [full log](logs/r10_c2_fail.txt) · [response](logs/r10_c2_fail.txt#L987) |
| 11 (12) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r11_c0_pass.txt) · [response](logs/r11_c0_pass.txt#L972) |
| 12 (13) | 5: Adaptiveness | REJECTED | 0 | `pass=true`, `complete=false` | [full log](logs/r12_c0_fail.txt) · [response](logs/r12_c0_fail.txt#L935) |
| 13 (14) | 5: Adaptiveness | REJECTED | 1 | `pass=true`, `complete=false` | [full log](logs/r13_c1_fail.txt) · [response](logs/r13_c1_fail.txt#L961) |
| 14 (15) | 5: Adaptiveness | REJECTED | 2 | Backtrack to 3; `pass=true`, `complete=false` | [full log](logs/r14_c2_fail.txt) · [response](logs/r14_c2_fail.txt#L987) |
| 15 (16) | 3: NonAbsorbing | ACCEPTED | 0 |  | [full log](logs/r15_c0_pass.txt) · [response](logs/r15_c0_pass.txt#L837) |
| 16 (17) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r16_c0_pass.txt) · [response](logs/r16_c0_pass.txt#L1064) |
| 17 (18) | 5: Adaptiveness | REJECTED | 0 | `pass=true`, `complete=false` | [full log](logs/r17_c0_fail.txt) · [response](logs/r17_c0_fail.txt#L935) |
| 18 (19) | 5: Adaptiveness | REJECTED | 1 | `pass=true`, `complete=false` | [full log](logs/r18_c1_fail.txt) · [response](logs/r18_c1_fail.txt#L961) |
| 19 (20) | 5: Adaptiveness | REJECTED | 2 | `pass=true`, `complete=false` | [full log](logs/r19_c2_fail.txt) · [response](logs/r19_c2_fail.txt#L987) |
| 20 (21) | 5: Adaptiveness | REJECTED | 3 | `pass=true`, `complete=false` | [full log](logs/r20_c3_fail.txt) · [response](logs/r20_c3_fail.txt#L1013) |
| 21 (22) | 5: Adaptiveness | REJECTED | 4 | `pass=true`, `complete=false` | [full log](logs/r21_c4_fail.txt) · [response](logs/r21_c4_fail.txt#L1039) |
| 22 (23) | 5: Adaptiveness | REJECTED | 5 | Backtrack to 2; `pass=true`, `complete=false` | [full log](logs/r22_c5_fail.txt) · [response](logs/r22_c5_fail.txt#L1065) |
| 23 (24) | 2: Completeness1 | ACCEPTED | 0 |  | [full log](logs/r23_c0_pass.txt) · [response](logs/r23_c0_pass.txt#L820) |
| 24 (25) | 3: NonAbsorbing | ACCEPTED | 0 |  | [full log](logs/r24_c0_pass.txt) · [response](logs/r24_c0_pass.txt#L894) |
| 25 (26) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r25_c0_pass.txt) · [response](logs/r25_c0_pass.txt#L1156) |
| 26 (27) | 5: Adaptiveness | REJECTED | 0 | `pass=true`, `complete=false` | [full log](logs/r26_c0_fail.txt) · [response](logs/r26_c0_fail.txt#L935) |
| 27 (28) | 5: Adaptiveness | REJECTED | 1 | `pass=true`, `complete=false` | [full log](logs/r27_c1_fail.txt) · [response](logs/r27_c1_fail.txt#L961) |
| 28 (29) | 5: Adaptiveness | REJECTED | 2 | Backtrack to 1c; `pass=true`, `complete=false` | [full log](logs/r28_c2_fail.txt) · [response](logs/r28_c2_fail.txt#L987) |
| 29 (30) | 1c: StepMeasurability | ACCEPTED | 0 |  | [full log](logs/r29_c0_pass.txt) · [response](logs/r29_c0_pass.txt#L784) |
| 30 (31) | 2: Completeness1 | ACCEPTED | 0 |  | [full log](logs/r30_c0_pass.txt) · [response](logs/r30_c0_pass.txt#L869) |
| 31 (32) | 3: NonAbsorbing | ACCEPTED | 0 |  | [full log](logs/r31_c0_pass.txt) · [response](logs/r31_c0_pass.txt#L951) |
| 32 (33) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r32_c0_pass.txt) · [response](logs/r32_c0_pass.txt#L1156) |
| 33 (34) | 5: Adaptiveness | REJECTED | 0 | `pass=true`, `complete=false` | [full log](logs/r33_c0_fail.txt) · [response](logs/r33_c0_fail.txt#L935) |
| 34 (35) | 5: Adaptiveness | REJECTED | 1 | `pass=true`, `complete=false` | [full log](logs/r34_c1_fail.txt) · [response](logs/r34_c1_fail.txt#L961) |
| 35 (36) | 5: Adaptiveness | REJECTED | 2 | Backtrack to 1; `pass=true`, `complete=false` | [full log](logs/r35_c2_fail.txt) · [response](logs/r35_c2_fail.txt#L987) |
| 36 (37) | 1: ConstructAlgorithmComponents | ACCEPTED | 0 | Revised interleaved design | [full log](logs/r36_c0_pass.txt) · [response](logs/r36_c0_pass.txt#L737) |
| 37 (38) | 1c: StepMeasurability | ACCEPTED | 0 |  | [full log](logs/r37_c0_pass.txt) · [response](logs/r37_c0_pass.txt#L845) |
| 38 (39) | 2: Completeness1 | ACCEPTED | 0 |  | [full log](logs/r38_c0_pass.txt) · [response](logs/r38_c0_pass.txt#L937) |
| 39 (40) | 3: NonAbsorbing | ACCEPTED | 0 |  | [full log](logs/r39_c0_pass.txt) · [response](logs/r39_c0_pass.txt#L970) |
| 40 (41) | 4: NotRandomSearch | ACCEPTED | 0 |  | [full log](logs/r40_c0_pass.txt) · [response](logs/r40_c0_pass.txt#L1175) |
| 41 (42) | 5: Adaptiveness | REJECTED | 0 |  | [full log](logs/r41_c0_fail.txt) · [response](logs/r41_c0_fail.txt#L954) |
| 42 (43) | 5: Adaptiveness | ACCEPTED | 1 | Adaptiveness accepted | [full log](logs/r42_c1_pass.txt) · [response](logs/r42_c1_pass.txt#L1234) |
| 43 (44) | 6: QueryNonInjectivity | ACCEPTED | 0 |  | [full log](logs/r43_c0_pass.txt) · [response](logs/r43_c0_pass.txt#L1123) |
| 44 (45) | 7: AlgorithmInfrastructure | ACCEPTED | 0 |  | [full log](logs/r44_c0_pass.txt) · [response](logs/r44_c0_pass.txt#L1146) |
| 45 (46) | 7a: InitMeasurability | ACCEPTED | 0 |  | [full log](logs/r45_c0_pass.txt) · [response](logs/r45_c0_pass.txt#L1148) |
| 46 (47) | 7b: QueryMeasurability | ACCEPTED | 0 |  | [full log](logs/r46_c0_pass.txt) · [response](logs/r46_c0_pass.txt#L1166) |
| 47 (48) | 8: ConstructAlgorithmStructure | ACCEPTED | 0 |  | [full log](logs/r47_c0_pass.txt) · [response](logs/r47_c0_pass.txt#L1206) |
| 48 (49) | 9a: PotentialDesign | ACCEPTED | 0 |  | [full log](logs/r48_c0_pass.txt) · [response](logs/r48_c0_pass.txt#L1243) |
| 49 (50) | 9b: DefinePotential | REJECTED | 0 |  | [full log](logs/r49_c0_fail.txt) · [response](logs/r49_c0_fail.txt#L1374) |
| 50 (51) | 9b: DefinePotential | REJECTED | 1 |  | [full log](logs/r50_c1_fail.txt) · [response](logs/r50_c1_fail.txt#L1391) |
| 51 (52) | 9b: DefinePotential | ACCEPTED | 2 |  | [full log](logs/r51_c2_pass.txt) · [response](logs/r51_c2_pass.txt#L1524) |
| 52 (53) | 9c: PotentialOpt | REJECTED | 0 |  | [full log](logs/r52_c0_fail.txt) · [response](logs/r52_c0_fail.txt#L1300) |
| 53 (54) | 9c: PotentialOpt | REJECTED | 1 |  | [full log](logs/r53_c1_fail.txt) · [response](logs/r53_c1_fail.txt#L1355) |
| 54 (55) | 9c: PotentialOpt | ACCEPTED | 2 |  | [full log](logs/r54_c2_pass.txt) · [response](logs/r54_c2_pass.txt#L1410) |
| 55 (56) | 9d: PotentialFineGrained | ACCEPTED | 0 |  | [full log](logs/r55_c0_pass.txt) · [response](logs/r55_c0_pass.txt#L1321) |
| 56 (57) | 9e: PotentialMeasurability | ACCEPTED | 0 |  | [full log](logs/r56_c0_pass.txt) · [response](logs/r56_c0_pass.txt#L1354) |
| 57 (58) | 9f: ConstructPotentialStructure | ACCEPTED | 0 |  | [full log](logs/r57_c0_pass.txt) · [response](logs/r57_c0_pass.txt#L1363) |
| 58 (59) | 10a: DriftDesign | ACCEPTED | 0 |  | [full log](logs/r58_c0_pass.txt) · [response](logs/r58_c0_pass.txt#L1480) |
| 59 (60) | 10b: DefineDriftConstants | ACCEPTED | 0 |  | [full log](logs/r59_c0_pass.txt) · [response](logs/r59_c0_pass.txt#L1502) |
| 60 (61) | 10c: DriftConstantProperties | REJECTED | 0 |  | [full log](logs/r60_c0_fail.txt) · [response](logs/r60_c0_fail.txt#L1426) |
| 61 (62) | 10c: DriftConstantProperties | REJECTED | 1 |  | [full log](logs/r61_c1_fail.txt) · [response](logs/r61_c1_fail.txt#L1629) |
| 62 (63) | 10c: DriftConstantProperties | ACCEPTED | 2 |  | [full log](logs/r62_c2_pass.txt) · [response](logs/r62_c2_pass.txt#L1788) |
| 63 (64) | 10d: DefineDriftSets | ACCEPTED | 0 |  | [full log](logs/r63_c0_pass.txt) · [response](logs/r63_c0_pass.txt#L1527) |
| 64 (65) | 10e: DriftSetMeasurability | ACCEPTED | 0 |  | [full log](logs/r64_c0_pass.txt) · [response](logs/r64_c0_pass.txt#L1549) |
| 65 (66) | 10f: PositiveDrift | REJECTED | 0 |  | [full log](logs/r65_c0_fail.txt) · [response](logs/r65_c0_fail.txt#L1595) |
| 66 (67) | 10f: PositiveDrift | REJECTED | 1 |  | [full log](logs/r66_c1_fail.txt) · [response](logs/r66_c1_fail.txt#L1965) |
| 67 (68) | 10f: PositiveDrift | ACCEPTED | 2 |  | [full log](logs/r67_c2_pass.txt) · [response](logs/r67_c2_pass.txt#L2311) |
| 68 (69) | 10g: NegativeDriftAndJump | ACCEPTED | 0 |  | [full log](logs/r68_c0_pass.txt) · [response](logs/r68_c0_pass.txt#L1932) |
| 69 (70) | 10h: DriftSetMass | ACCEPTED | 0 |  | [full log](logs/r69_c0_pass.txt) · [response](logs/r69_c0_pass.txt#L2302) |
| 70 (71) | 10i: JumpMass | ACCEPTED | 0 |  | [full log](logs/r70_c0_pass.txt) · [response](logs/r70_c0_pass.txt#L2368) |
| 71 (72) | 10j: RuntimeBound | ACCEPTED | 0 | Final runtime theorem accepted | [full log](logs/r71_c0_pass.txt) · [response](logs/r71_c0_pass.txt#L2462) |
