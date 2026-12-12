module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[1, 0], #[1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 1]⟩, ⟨2, 1, 0, 0, #[0, 2]⟩, ⟨2, 1, 0, 0, #[1, 1]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (1 : ActiveMask 0) ReplayCompact.Counts2.actions1 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) ReplayCompact.Counts2.actions1 ReplayCompact.Counts2.actionsOK1 _ keysOK0⟩

def keys1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 0, 0]⟩, ⟨3, 3, 0, 0, #[0, 0, 1]⟩, ⟨3, 3, 0, 0, #[0, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[0, 0, 1]⟩, ⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (3 : ActiveMask 1) ReplayCompact.Counts3.actions2 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions2 ReplayCompact.Counts3.actionsOK2 _ keysOK1⟩

def keys2 : List PatternKey := [⟨3, 7, 0, 0, #[0, 0, 0]⟩, ⟨3, 7, 0, 0, #[0, 0, 1]⟩, ⟨3, 7, 0, 0, #[0, 1, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (7 : ActiveMask 1) ReplayCompact.Counts3.actions3 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions3 ReplayCompact.Counts3.actionsOK3 _ keysOK2⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨2, 1, 0, 0, #[0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨2, 1, 0, 0, #[0, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨2, 1, 0, 0, #[1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨3, 3, 0, 0, #[0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨3, 3, 0, 0, #[0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨3, 3, 0, 0, #[0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨3, 3, 0, 0, #[1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨3, 3, 0, 1, #[0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨3, 3, 0, 1, #[1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨3, 7, 0, 0, #[0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨3, 7, 0, 0, #[0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨3, 7, 0, 0, #[0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 1, #[0, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨3, 7, 0, 1, #[0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 1, #[1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨3, 7, 0, 1, #[1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys7[0]? = some ⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys7[24]? = some ⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys13[0]? = some ⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys13[19]? = some ⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys13[54]? = some ⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[0]? = some ⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[35]? = some ⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[59]? = some ⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[94]? = some ⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[129]? = some ⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys15[177]? = some ⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys30[0]? = some ⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys30[19]? = some ⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[0]? = some ⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[16]? = some ⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[51]? = some ⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[86]? = some ⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[110]? = some ⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[0]? = some ⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[16]? = some ⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 0]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-9154084137073987092537939737355583) 10222334440240441893669414648152064, #[(⟨2, 1, 0, 0, #[0, 0]⟩, 1), (⟨2, 1, 0, 0, #[0, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target3, maskMove1), (target9, maskMove2)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-60095881) 67108864, #[(⟨2, 1, 0, 0, #[0, 0]⟩, 1), (⟨2, 1, 0, 0, #[0, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove3), (target6, maskMove4), (target11, maskMove2)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove3), (target5, maskMove1), (target11, maskMove2)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-57490125120644918292064737059969629) 168668518263967291245545341694509056, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove1), (target14, maskMove5), (target19, maskMove6), (target23, maskMove7), (target29, maskMove8)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-122800037088270267021389513043277) 567907468902246771870523036008448, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove1), (target16, maskMove9), (target19, maskMove6), (target25, maskMove10), (target29, maskMove8)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-11405594728686237534374981446971445) 21083564782995911405693167711813632, #[(⟨3, 3, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove1), (target18, maskMove11), (target23, maskMove7), (target25, maskMove10), (target29, maskMove8)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-951429) 33554432, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove1), (target15, maskMove5), (target21, maskMove6), (target21, maskMove7), (target30, maskMove8)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (44497382034469532177814947877025) 1277791805030055236708676831019008, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove12), (target17, maskMove9), (target21, maskMove6), (target26, maskMove13), (target30, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (2336977) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1956691) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove14), (target19, maskMove15), (target27, maskMove16), (target29, maskMove17), (target32, maskMove18)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-1956691) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-12268175) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove2), (target24, maskMove19), (target29, maskMove17), (target29, maskMove20), (target32, maskMove18)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-15620521) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove2), (target20, maskMove15), (target28, maskMove16), (target28, maskMove17), (target33, maskMove18)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-10294419) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove21), (target22, maskMove22), (target28, maskMove16), (target31, maskMove20), (target33, maskMove18)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-10294419) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows00000
