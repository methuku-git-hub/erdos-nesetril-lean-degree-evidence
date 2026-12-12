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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (32703 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (32703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 61375, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 65471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (259903 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (259903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (260094 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (260094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 61375, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 61375, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 61438, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 61438, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 65471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 128831, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 128831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 128893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[10]? = some ⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[11]? = some ⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 128959, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 128959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[9]? = some ⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[10]? = some ⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[11]? = some ⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 129022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 259903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 259967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1011695) 67108864, #[(⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove64), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove65), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove61), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove38), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove39), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove66), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove57), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove63), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove46), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove47), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove67), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove68), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-564691) 33554432, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove51), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove52), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove35), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove39), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove55), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove56), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove43), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove57), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove47), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1461379) 67108864, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove1), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove3), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove5), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove17), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove19), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove67), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove68), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-845197) 33554432, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove60), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove52), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove3), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove36), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove61), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove62), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove56), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove19), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove44), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove63), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove68), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-435153) 16777216, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove34), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove35), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove5), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove36), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove69), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove70), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove44), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove71), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove47), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove67), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove68), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1803441) 67108864, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove64), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove65), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove61), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove69), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove66), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove57), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove63), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove71), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove47), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove67), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove68), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-1803441) 67108864, #[(⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2302885) 67108864, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove51), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove52), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove35), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove72), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove55), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove56), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove73), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove74), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove59), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1620005) 67108864, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove1), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove5), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove17), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove19), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove21), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove31), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-1620005) 67108864, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1750903) 67108864, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove34), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove35), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove5), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove36), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove38), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove72), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove42), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove73), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove21), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove44), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove46), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove59), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove31), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-338029) 16777216, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove64), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove65), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove61), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove38), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove72), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove40), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove66), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove74), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove63), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove46), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove59), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove48), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove31), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-338029) 16777216, #[(⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-194665) 16777216, #[(⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove50), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove51), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove52), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove37), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove53), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove54), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove72), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove41), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove55), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove56), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove73), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove45), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove74), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove58), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove59), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove49), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1367943) 67108864, #[(⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove1), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove2), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove3), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove4), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove5), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove6), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove8), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove9), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove10), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove12), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove13), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove15), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove16), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove17), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove18), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove19), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove20), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove21), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove22), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove23), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove24), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove25), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove26), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove27), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove28), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove29), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove30), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-1367943) 67108864, #[(⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13840
