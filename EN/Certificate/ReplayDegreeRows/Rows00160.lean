module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2063
  destination := 61
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2079
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2319
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2335
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10255
  destination := 126
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10271
  destination := 127
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10511
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10527
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 4
  source := 18447
  destination := 126
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 4
  source := 18463
  destination := 127
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18703
  destination := 254
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18719
  destination := 255
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26639
  destination := 254
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26655
  destination := 255
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26895
  destination := 510
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26911
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 4
  source := 287
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8479
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 4
  source := 16671
  destination := 127
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24863
  destination := 255
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 271
  destination := 61
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8463
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16655
  destination := 126
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24847
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8207
  destination := 61
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨2, 1, 0, 0, #[1, 3]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (1 : ActiveMask 0) ReplayCompact.Counts2.actions1 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) ReplayCompact.Counts2.actions1 ReplayCompact.Counts2.actionsOK1 _ keysOK0⟩

def keys1 : List PatternKey := [⟨3, 3, 0, 0, #[2, 1, 0]⟩, ⟨3, 3, 0, 1, #[2, 0, 1]⟩, ⟨3, 3, 0, 1, #[3, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (3 : ActiveMask 1) ReplayCompact.Counts3.actions2 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions2 ReplayCompact.Counts3.actionsOK2 _ keysOK1⟩

def keys2 : List PatternKey := [⟨3, 7, 0, 0, #[1, 2, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (7 : ActiveMask 1) ReplayCompact.Counts3.actions3 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions3 ReplayCompact.Counts3.actionsOK3 _ keysOK2⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[1, 3]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨2, 1, 0, 0, #[1, 3]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[2, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨3, 3, 0, 0, #[2, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[2, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨3, 3, 0, 1, #[2, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[3, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨3, 3, 0, 1, #[3, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[1, 2, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨3, 7, 0, 0, #[1, 2, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys7[38]? = some ⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys7[40]? = some ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys7[44]? = some ⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys13[49]? = some ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[89]? = some ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys30[39]? = some ⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[106]? = some ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys15[1]? = some ⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys15[12]? = some ⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys15[15]? = some ⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys15[19]? = some ⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys29[31]? = some ⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys29[85]? = some ⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys31[43]? = some ⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys31[89]? = some ⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[32]? = some ⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[52]? = some ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[106]? = some ⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[126]? = some ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[27]? = some ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[51]? = some ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys31[4]? = some ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys61[5]? = some ⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys61[16]? = some ⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys61[22]? = some ⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys63[9]? = some ⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys63[20]? = some ⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys63[25]? = some ⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[0]? = some ⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[6]? = some ⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[11]? = some ⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[30]? = some ⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[36]? = some ⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[23]? = some ⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[29]? = some ⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[34]? = some ⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[53]? = some ⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[59]? = some ⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[0]? = some ⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[6]? = some ⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[12]? = some ⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[31]? = some ⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[22]? = some ⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[28]? = some ⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[34]? = some ⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[53]? = some ⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys510[0]? = some ⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys510[5]? = some ⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys511[8]? = some ⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys511[13]? = some ⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-289201943076432373691927952203237935) 48576533260022579878717058408018608128, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove0), (target28, maskMove1), (target31, maskMove2), (target33, maskMove3), (target38, maskMove4), (target36, maskMove5), (target41, maskMove6), (target43, maskMove7), (target47, maskMove8), (target36, maskMove9), (target41, maskMove10), (target43, maskMove11), (target47, maskMove12), (target46, maskMove13), (target50, maskMove14), (target51, maskMove15), (target53, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-199767) 33554432, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def row2 : WeightedRow := ⟨mkRat (-199767) 33554432, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-10212685) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove17), (target7, maskMove18), (target9, maskMove19), (target9, maskMove20), (target11, maskMove21)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove22), (target8, maskMove23), (target9, maskMove19), (target10, maskMove24), (target11, maskMove21)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (4337909) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove18), (target15, maskMove25), (target18, maskMove26), (target18, maskMove27), (target22, maskMove28), (target19, maskMove29), (target23, maskMove30), (target23, maskMove31), (target25, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove33), (target16, maskMove34), (target18, maskMove26), (target20, maskMove35), (target22, maskMove28), (target21, maskMove36), (target23, maskMove30), (target24, maskMove37), (target25, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (1621405) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove18), (target17, maskMove38), (target19, maskMove29), (target21, maskMove36), (target23, maskMove30), (target21, maskMove39), (target23, maskMove31), (target24, maskMove37), (target25, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-5548018347023495365355994008750372447) 13856374333745918986868891555570122752, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove25), (target26, maskMove40), (target30, maskMove41), (target30, maskMove2), (target39, maskMove4), (target32, maskMove42), (target40, maskMove43), (target40, maskMove6), (target48, maskMove8), (target32, maskMove44), (target40, maskMove45), (target40, maskMove10), (target48, maskMove12), (target42, maskMove46), (target49, maskMove47), (target49, maskMove14), (target54, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (791394325817281970488770973126652743) 4618791444581972995622963851856707584, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove48), (target27, maskMove49), (target30, maskMove41), (target34, maskMove3), (target39, maskMove4), (target35, maskMove50), (target40, maskMove43), (target44, maskMove7), (target48, maskMove8), (target35, maskMove51), (target40, maskMove45), (target44, maskMove11), (target48, maskMove12), (target45, maskMove52), (target49, maskMove47), (target52, maskMove15), (target54, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (5749293) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-445845933830270610350900758663313) 108252924482389992084913215277891584, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove53), (target29, maskMove54), (target32, maskMove42), (target35, maskMove50), (target40, maskMove43), (target35, maskMove5), (target40, maskMove6), (target44, maskMove7), (target48, maskMove8), (target37, maskMove55), (target42, maskMove46), (target45, maskMove52), (target49, maskMove47), (target45, maskMove13), (target49, maskMove14), (target52, maskMove15), (target54, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-276393) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2727333) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove56), (target1, maskMove57), (target4, maskMove58)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00160
