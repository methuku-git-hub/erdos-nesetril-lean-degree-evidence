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

namespace EN.Certificate.ReplayDegreeRows.Rows13776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (15356 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (15356 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (259964 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (259964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 48060, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[8]? = some ⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (433435) 67108864, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove240), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove242), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-53751) 8388608, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (233917) 33554432, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove248), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (233917) 33554432, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-115321) 16777216, #[(⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove249), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove242), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove247), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (1269385) 67108864, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove181), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (1269385) 67108864, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1962673) 33554432, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1247975) 33554432, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2006087) 33554432, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove244), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove245), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-2006087) 33554432, #[(⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (1725797) 33554432, #[(⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove250), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove251), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove252), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove253), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove254), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (1725797) 33554432, #[(⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove250), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove251), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove252), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove253), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove254), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-4969747) 67108864, #[(⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove255), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove256), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove252), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove257), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove258), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove259), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove254), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-329097) 67108864, #[(⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove250), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove261), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove257), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove262), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-329097) 67108864, #[(⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove250), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove261), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove257), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove262), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove229), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13776
