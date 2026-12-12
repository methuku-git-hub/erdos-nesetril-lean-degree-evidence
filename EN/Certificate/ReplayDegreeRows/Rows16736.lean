module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (41982 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (41982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (43006 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (43006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (112118 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (112118 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (114489 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (114489 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (259964 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (259964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 378366, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (378366 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (378366 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 378878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (378878 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (378878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[14]? = some ⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[15]? = some ⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[16]? = some ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[9]? = some ⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 114489, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 378366, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 378366, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[9]? = some ⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[10]? = some ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[11]? = some ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 378878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 378878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[12]? = some ⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[13]? = some ⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[14]? = some ⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[15]? = some ⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[16]? = some ⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[9]? = some ⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-578485) 33554432, #[(⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove33), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove34), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove95), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove82), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove38), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove96), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove97), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove70), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove88), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove92), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove86), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove81), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove94), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-231781) 16777216, #[(⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove87), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove82), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove90), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove91), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove92), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove93), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove94), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-919907) 67108864, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove58), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove60), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove55), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-750963) 67108864, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove62), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove36), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove63), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove52), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove56), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-595021) 67108864, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-960065) 67108864, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove33), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove34), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove36), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove38), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove73), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove46), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-960065) 67108864, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-42889) 4194304, #[(⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove50), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove52), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove73), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove98), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove55), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove56), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove46), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-157621) 16777216, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove58), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove60), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove55), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-143859) 33554432, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove62), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove36), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove63), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove40), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove52), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove56), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-34315) 4194304, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove99), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1921) 262144, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove33), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove34), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove36), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove38), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove40), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove42), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove46), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove99), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-1921) 262144, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-241539) 33554432, #[(⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove0), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove50), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove52), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove42), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove44), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove54), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove55), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove56), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove46), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove99), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (43433) 33554432, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove74), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove58), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove60), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove66), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove67), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove68), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove69), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (43433) 33554432, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16736
