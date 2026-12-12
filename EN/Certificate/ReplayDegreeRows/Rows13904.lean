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

namespace EN.Certificate.ReplayDegreeRows.Rows13904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (32767 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (32767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (262143 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (262143 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 15359, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[9]? = some ⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[10]? = some ⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[11]? = some ⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[12]? = some ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[13]? = some ⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[12]? = some ⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[13]? = some ⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[12]? = some ⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[13]? = some ⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[12]? = some ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[13]? = some ⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-572833) 67108864, #[(⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove150), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-572833) 67108864, #[(⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def row2 : WeightedRow := ⟨mkRat (-572833) 67108864, #[(⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-343825) 67108864, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-441451) 33554432, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove160), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove162), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1176177) 67108864, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove134), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-21537) 67108864, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-262961) 33554432, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove164), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove165), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-262961) 33554432, #[(⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-304169) 33554432, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove100), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-304169) 33554432, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-873921) 67108864, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove134), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove135), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove143), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-411763) 67108864, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1324581) 67108864, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove164), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove165), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-1324581) 67108864, #[(⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1530961) 33554432, #[(⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13904
