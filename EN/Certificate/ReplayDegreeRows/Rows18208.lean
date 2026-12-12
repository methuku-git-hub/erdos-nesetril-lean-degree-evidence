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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (32767 : ActiveMask 4) ReplayCompact.Counts6.actions155 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (32767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions155 ReplayCompact.Counts6.actionsOK155 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (262143 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (262143 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (375791 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (375791 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (375807 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (375807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (376830 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (376830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (376831 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (376831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (385023 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (385023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (393215 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (393215 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (458751 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (458751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (524287 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (524287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sevenTargetsWithImagesOK (1015807 : ActiveMask 5) ReplayCompact.Counts7.images1041 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sevenTargetsWithImagesOK (1048575 : ActiveMask 5) ReplayCompact.Counts7.images1042 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sevenTargetsWithImagesOK_sound (1048575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1042 ReplayCompact.Counts7.imagesOK1042 _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (2097151 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (2097151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-834643) 33554432, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove328), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove329), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove330), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove331), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove323), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove332), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-834643) 33554432, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove328), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove329), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove330), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove331), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove323), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove332), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1266863) 67108864, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove263), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove264), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove333), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove266), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove334), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove326), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove335), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove273), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove330), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove336), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove323), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove327), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove332), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove337), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove338), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-1266863) 67108864, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-127371) 4194304, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove328), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove281), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove283), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove326), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove285), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove339), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove337), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove287), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove340), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove338), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-127371) 4194304, #[(⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015807, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove328), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove281), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove283), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove326), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove285), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove339), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove337), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove287), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove340), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove338), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-558195) 16777216, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove341), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove342), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove343), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove344), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove348), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove350), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove356), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove358), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove359), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove360), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove364), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove366), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove372), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-558195) 16777216, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-36225) 8388608, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove374), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove375), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove344), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove376), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove377), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove348), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove378), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove379), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove380), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove381), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove356), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove382), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove383), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove360), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove384), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove385), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove364), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove386), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove387), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove388), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove389), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove372), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove390), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-36225) 8388608, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def row10 : WeightedRow := ⟨mkRat (-36225) 8388608, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def row11 : WeightedRow := ⟨mkRat (-36225) 8388608, #[(⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2097151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1613315) 67108864, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove391), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove342), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove343), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove344), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove348), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove350), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove352), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove356), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove358), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove359), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove360), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove364), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove366), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove368), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove372), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-27525) 67108864, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove392), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove393), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove343), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove376), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove345), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove394), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove378), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove395), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove351), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove380), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove353), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove396), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove382), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove397), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove359), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove384), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove361), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove398), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove386), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove399), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove367), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove388), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove369), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove400), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove390), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-27525) 67108864, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-11347) 1048576, #[(⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393215, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2097151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove401), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove402), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove346), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove394), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove347), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove377), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove348), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove378), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove349), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove403), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove354), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove396), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove355), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove381), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove356), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove382), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove357), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove404), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove362), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove398), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove363), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove385), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove364), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove386), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove365), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove405), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove370), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove400), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove371), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove389), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove372), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove390), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove373)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows18208
