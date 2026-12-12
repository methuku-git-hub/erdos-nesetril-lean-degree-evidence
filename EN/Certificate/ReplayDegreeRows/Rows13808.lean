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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15356 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15356 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (32701 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (32701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (32703 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (32703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 61373, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65469, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (259903 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (259903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (259964 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (259964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (260094 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (260094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 15357, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 61373, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61375, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65469, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 260095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-4749035) 67108864, #[(⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove265), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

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
  replayPatternAt 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3158049) 67108864, #[(⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove244), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove245), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove241), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove265), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-3158049) 67108864, #[(⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (146821) 33554432, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove181), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove182), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove183), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove190), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove191), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (146821) 33554432, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1488745) 67108864, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove215), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove184), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove216), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove185), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove219), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove192), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove220), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove193), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove265), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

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
  replayPatternAt 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1766917) 67108864, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove248), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove232), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove186), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove233), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove187), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove217), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove188), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove218), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove189), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove234), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove194), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove235), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove195), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove221), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove196), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove222), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove197), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove265), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-1766917) 67108864, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-670055) 16777216, #[(⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61373, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128957, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove214), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove249), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove198), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove242), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove199), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove223), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove200), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove224), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove201), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove236), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove202), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove237), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove203), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove225), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove204), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove205), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove246), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove206), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove243), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove207), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove227), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove208), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove228), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove209), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove238), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove210), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove239), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove211), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove265), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove212), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove230), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove213)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-144793) 16777216, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove270), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove271), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove272), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove273), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove274), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove275), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove276), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove277), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove278), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove279), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove280), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove281), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove282), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove283), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove284), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove285), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove286), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove287), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove288), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove289), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove290), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove291), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove292), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove293), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove294), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove295), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove296), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove297), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove298), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove299), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove300), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove301), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove302)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-653667) 33554432, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove270), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove303), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove272), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove304), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove274), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove305), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove276), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove306), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove278), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove307), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove280), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove308), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove282), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove309), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove284), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove310), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove286), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove311), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove288), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove312), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove290), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove313), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove292), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove314), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove294), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove315), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove296), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove316), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove298), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove317), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove300), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove318), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove302)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (85431) 16777216, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove270), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove319), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove273), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove304), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove274), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove320), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove277), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove306), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove278), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove321), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove281), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove308), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove282), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove322), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove285), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove310), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove286), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove323), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove289), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove312), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove290), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove324), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove293), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove314), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove294), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove325), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove297), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove316), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove298), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove326), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove301), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove318), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove302)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-812995) 67108864, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove327), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove328), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove275), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove305), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove276), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove320), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove277), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove306), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove278), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove329), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove283), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove309), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove284), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove322), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove285), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove310), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove286), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove330), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove291), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove313), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove292), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove324), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove293), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove314), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove294), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove331), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove299), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove317), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove300), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove326), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove301), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove318), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove302)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-812995) 67108864, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def row14 : WeightedRow := ⟨mkRat (-812995) 67108864, #[(⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-16735) 67108864, #[(⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61375, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove270), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove271), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove272), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove273), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove274), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove275), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove276), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove277), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove278), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove279), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove280), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove281), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove282), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove283), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove284), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove285), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove286), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove287), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove288), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove289), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove290), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove291), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove292), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove293), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove294), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove295), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove296), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove297), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove298), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove299), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove300), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove301), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove302)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13808
