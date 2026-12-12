module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13632
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (15356 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (15356 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 61374, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 65469, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (259964 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (259964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[11]? = some ⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 61374, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 61374, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 61374, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 61374, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[10]? = some ⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[11]? = some ⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 65469, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 65469, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[8]? = some ⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[9]? = some ⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[10]? = some ⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[11]? = some ⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (171433) 67108864, #[(⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (136803) 33554432, #[(⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove244), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove245), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (136803) 33554432, #[(⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (351873) 67108864, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove181), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (351873) 67108864, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (24381) 8388608, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-137917) 67108864, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-237353) 16777216, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove244), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove245), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-237353) 16777216, #[(⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (3653199) 67108864, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (921601) 67108864, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove240), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove242), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-759549) 67108864, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-224871) 33554432, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-384993) 67108864, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove244), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove245), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-384993) 67108864, #[(⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (3022823) 67108864, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13760
