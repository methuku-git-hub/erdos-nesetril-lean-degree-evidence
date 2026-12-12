module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskMoves.Rows18048
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (32767 : ActiveMask 4) ReplayCompact.Counts6.actions155 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (32767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions155 ReplayCompact.Counts6.actionsOK155 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (375807 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (375807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (376831 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (376831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (393215 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (393215 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (524287 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (524287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sevenTargetsWithImagesOK (1048575 : ActiveMask 5) ReplayCompact.Counts7.images1042 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sevenTargetsWithImagesOK_sound (1048575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1042 ReplayCompact.Counts7.imagesOK1042 _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (2097151 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (2097151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 375807, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[8]? = some ⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-11347) 1048576, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove401), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove402), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove394), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove377), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove348), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove378), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove403), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove396), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove381), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove356), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove382), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove404), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove398), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove385), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove364), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove386), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove405), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove400), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove389), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove372), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove390), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-11347) 1048576, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (186713) 67108864, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove406), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove342), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove343), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove344), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove407), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove350), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove408), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove358), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove359), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove360), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove409), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove366), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove410), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (186713) 67108864, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (186713) 67108864, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove406), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove342), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove343), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove344), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove407), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove350), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove408), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove358), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove359), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove360), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove409), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove366), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove410), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (186713) 67108864, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-83563) 8388608, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove411), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove412), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove350), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove395), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove413), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove380), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove414), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove396), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove381), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove408), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove415), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove416), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove366), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove399), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove417), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove388), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove418), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove400), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove389), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove410), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove419), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-83563) 8388608, #[(⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2097151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows18224
