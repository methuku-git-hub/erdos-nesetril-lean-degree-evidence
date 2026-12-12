module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨3, 7, 0, 0, #[0, 0, 2]⟩, ⟨3, 7, 0, 0, #[0, 1, 1]⟩, ⟨3, 7, 0, 1, #[0, 1, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7 : ActiveMask 1) ReplayCompact.Counts3.actions3 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions3 ReplayCompact.Counts3.actionsOK3 _ keysOK0⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨3, 7, 0, 0, #[0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨3, 7, 0, 0, #[0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 1, #[0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨3, 7, 0, 1, #[0, 1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 1, #[1, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨3, 7, 0, 1, #[1, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[4]? = some ⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[39]? = some ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[95]? = some ⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[98]? = some ⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[104]? = some ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[114]? = some ⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[130]? = some ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[133]? = some ⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[142]? = some ⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[154]? = some ⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[157]? = some ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[166]? = some ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[190]? = some ⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[1]? = some ⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[20]? = some ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[26]? = some ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[61]? = some ⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[120]? = some ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[1]? = some ⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[20]? = some ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys31[49]? = some ⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys31[65]? = some ⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys31[93]? = some ⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys59[13]? = some ⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys59[97]? = some ⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys59[110]? = some ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys59[131]? = some ⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[53]? = some ⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[132]? = some ⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[174]? = some ⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[190]? = some ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[0]? = some ⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[53]? = some ⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys185[159]? = some ⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[58]? = some ⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[121]? = some ⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[137]? = some ⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[48]? = some ⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[85]? = some ⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[96]? = some ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[0]? = some ⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[41]? = some ⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys207[57]? = some ⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[34]? = some ⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[68]? = some ⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[123]? = some ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[186]? = some ⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[97]? = some ⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[139]? = some ⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[194]? = some ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[215]? = some ⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[108]? = some ⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[129]? = some ⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[157]? = some ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[169]? = some ⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[190]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[218]? = some ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-11259031) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target5, maskMove1), (target18, maskMove2), (target19, maskMove3), (target23, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-4269325) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target7, maskMove5), (target18, maskMove2), (target21, maskMove6), (target23, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-6264005) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove1), (target24, maskMove7), (target31, maskMove8), (target32, maskMove9), (target41, maskMove10), (target45, maskMove11), (target51, maskMove12), (target54, maskMove13), (target58, maskMove14)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (253225) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove1), (target27, maskMove15), (target31, maskMove8), (target38, maskMove16), (target41, maskMove10), (target47, maskMove17), (target51, maskMove12), (target55, maskMove18), (target58, maskMove14)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-7656783) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove1), (target28, maskMove19), (target32, maskMove9), (target38, maskMove16), (target41, maskMove10), (target50, maskMove20), (target54, maskMove13), (target55, maskMove18), (target58, maskMove14)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-603485) 4194304, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove1), (target37, maskMove21), (target45, maskMove11), (target47, maskMove17), (target51, maskMove12), (target50, maskMove20), (target54, maskMove13), (target55, maskMove18), (target58, maskMove14)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-12041101) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove1), (target25, maskMove7), (target33, maskMove8), (target33, maskMove9), (target42, maskMove10), (target44, maskMove22), (target52, maskMove12), (target52, maskMove23), (target59, maskMove14)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (491539) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove24), (target30, maskMove25), (target33, maskMove8), (target39, maskMove16), (target42, maskMove10), (target48, maskMove26), (target52, maskMove12), (target56, maskMove18), (target59, maskMove14)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (491539) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1599183) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove1), (target35, maskMove21), (target44, maskMove22), (target48, maskMove26), (target52, maskMove12), (target48, maskMove20), (target52, maskMove23), (target56, maskMove18), (target59, maskMove14)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1847829) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove1), (target26, maskMove7), (target34, maskMove8), (target34, maskMove9), (target43, maskMove10), (target46, maskMove22), (target53, maskMove12), (target53, maskMove23), (target60, maskMove14)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (1294491) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove24), (target29, maskMove15), (target34, maskMove8), (target40, maskMove16), (target43, maskMove10), (target49, maskMove26), (target53, maskMove12), (target57, maskMove18), (target60, maskMove14)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (1294491) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-878417) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove1), (target36, maskMove21), (target46, maskMove22), (target49, maskMove26), (target53, maskMove12), (target49, maskMove20), (target53, maskMove23), (target57, maskMove18), (target60, maskMove14)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-827149) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target16, maskMove27), (target20, maskMove3), (target20, maskMove6), (target22, maskMove28)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove29), (target4, maskMove1), (target17, maskMove30), (target20, maskMove3), (target22, maskMove28)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00080
