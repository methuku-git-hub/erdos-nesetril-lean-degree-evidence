module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5907 : ActiveMask 4) ReplayCompact.Counts6.actions125 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions125 ReplayCompact.Counts6.actionsOK125 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39475 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39537 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40499 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40499 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (42419 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (42419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (42422 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (42422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44466 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44466 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48689 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48689 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (59004 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (59004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (113977 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (113977 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (375847 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (375847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (378106 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (378106 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (378107 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (378107 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (378111 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (378111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3191251) 67108864, #[(⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove315), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove269), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove317), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove277), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove319), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove321), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1454561) 67108864, #[(⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove323), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove324), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove271), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove325), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove279), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove305), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove326), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove332), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove330), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove327), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-1454561) 67108864, #[(⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2198903) 67108864, #[(⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove328), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove283), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove307), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove319), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove326), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove332), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove330), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove329), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove291), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove333), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove331), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove321), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove327), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-490171) 8388608, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove267), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove268), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove269), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove271), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove275), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove276), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove277), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove279), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove283), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove291), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (56807) 67108864, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove334), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove299), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove268), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove303), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove276), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove305), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove307), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove311), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3620125) 67108864, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove315), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove269), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove317), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove277), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove319), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove321), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (31301) 16777216, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove323), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove324), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove271), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove325), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove279), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove305), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove326), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove327), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (31301) 16777216, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (56807) 67108864, #[(⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove334), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove299), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove268), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove303), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove276), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove305), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove306), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove307), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove311), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1186821) 67108864, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove267), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove268), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove269), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove271), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove275), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove276), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove277), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove279), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove283), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove291), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (469423) 33554432, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove299), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove268), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove303), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove276), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove335), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove336), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove307), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove311), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-674433) 67108864, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove315), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove269), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove300), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove270), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove317), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove277), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove304), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove278), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove336), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove319), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove321), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (248095) 67108864, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove323), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove324), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove271), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove301), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove272), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove316), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove273), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove302), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove274), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove325), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove279), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove335), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove280), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove318), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove281), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove336), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove282), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove326), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove327), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (248095) 67108864, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-74939) 8388608, #[(⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove266), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove328), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove283), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove307), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove284), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove319), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove285), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove308), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove286), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove326), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove287), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove309), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove288), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove320), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove289), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove310), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove290), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove329), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove291), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove311), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove292), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove321), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove293), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove312), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove294), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove327), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove295), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove313), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove296), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove322), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove297), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove314), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove298)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14544
