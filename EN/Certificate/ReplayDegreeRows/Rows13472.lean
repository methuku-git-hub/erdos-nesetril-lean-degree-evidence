module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13440
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15279 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (16382 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (16382 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (112110 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (112110 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120702 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (128956 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (128956 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 45054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 48894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 49150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 61309, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 114558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 120702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[7]? = some ⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[8]? = some ⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 120830, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 122750, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[7]? = some ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[8]? = some ⟨7, 122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 122878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[5]? = some ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1436649) 67108864, #[(⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove130), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove107), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove122), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove111), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove136), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-785745) 67108864, #[(⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove137), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove81), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove109), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove82), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove123), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove110), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove111), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove136), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove135), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove117), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-883387) 67108864, #[(⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove134), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove113), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove125), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove135), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove117), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-750537) 67108864, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove73), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove74), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove75), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove81), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove82), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-111047) 8388608, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove105), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove74), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove106), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove107), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove109), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove82), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove110), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove111), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove113), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove117), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-31469) 2097152, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove121), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove75), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove106), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove122), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove123), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove110), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-165621) 33554432, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove129), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove130), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove107), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove122), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove131), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove111), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-165621) 33554432, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-94491) 16777216, #[(⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove134), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove113), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove135), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove117), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (69365) 33554432, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove138), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove73), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove75), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove81), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove82), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (69365) 33554432, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-280447) 33554432, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove121), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove75), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove106), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove122), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove123), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove110), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove125), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (401137) 67108864, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove129), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove130), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove107), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove122), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove108), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove131), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove111), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove124), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove112), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (401137) 67108864, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-19829) 8388608, #[(⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove134), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove113), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove125), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove114), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove132), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove115), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove126), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove116), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove135), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove117), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove127), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove118), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove133), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove119), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove128), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove120), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-123927) 67108864, #[(⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove72), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove73), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove74), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove75), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove76), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove77), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove78), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove79), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove80), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove81), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove82), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove83), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove84), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove85), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove86), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove87), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove88), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove89), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove90), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove91), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove92), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove93), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove94), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove95), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove96), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove97), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove98), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove99), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove100), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove101), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove102), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove103), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove104)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13472
