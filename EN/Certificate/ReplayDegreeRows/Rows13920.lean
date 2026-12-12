module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (32767 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (32767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (262143 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (262143 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 4095, 2, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[9]? = some ⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[10]? = some ⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[11]? = some ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1969811) 67108864, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove159), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove160), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove162), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-1969811) 67108864, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1610319) 33554432, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-367685) 16777216, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove164), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove165), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-367685) 16777216, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-210433) 8388608, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2163689) 67108864, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove159), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove160), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove162), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-2163689) 67108864, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-297117) 33554432, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove167), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-297117) 33554432, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-3278507) 67108864, #[(⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove168), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove162), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (66025) 16777216, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove100), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (66025) 16777216, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-458359) 16777216, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove134), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (3097) 16777216, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (227383) 67108864, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove164), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove165), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows13920
