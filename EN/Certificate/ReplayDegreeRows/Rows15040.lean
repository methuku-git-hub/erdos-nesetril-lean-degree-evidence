module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14976
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows15040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39548 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39548 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40572 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (42492 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (42492 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (43821 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (43821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44536, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (61176 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (61176 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (114036 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (114036 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (114168 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (114168 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120444, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (120444 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (120444 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (122681 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (122681 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (376056 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (376056 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (376058 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (376058 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (378106 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (378106 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (378358 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (378358 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (380278 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (380278 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (380406 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (380406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (380731 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (380731 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (380735 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (380735 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[14]? = some ⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44536, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[8]? = some ⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[9]? = some ⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 120444, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[6]? = some ⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[7]? = some ⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[8]? = some ⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-2726373) 67108864, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove77), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove148), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove101), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove149), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2411205) 33554432, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove109), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove113), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove150), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove151), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove149), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-6140065) 67108864, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove125), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove126), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove127), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove148), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove150), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove129), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove151), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove149), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-107399) 1048576, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove133), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove126), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove134), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove135), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-6629043) 67108864, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove137), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove113), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove127), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove148), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove150), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove134), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove138), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove101), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove149), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-5767347) 67108864, #[(⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove139), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove117), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove129), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove151), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove135), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove138), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove101), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove149), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-767369) 67108864, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove77), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove87), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove143), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove144), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove145), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5855209) 67108864, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove109), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove110), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove114), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove117), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (433245) 33554432, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove125), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove110), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove126), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove87), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove114), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove129), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-7078279) 67108864, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove133), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove126), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove134), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove135), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove143), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove145), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-9560411) 67108864, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove137), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove87), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove114), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove134), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove138), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove144), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove145), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-7932611) 67108864, #[(⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove139), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove117), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove129), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove135), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove143), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove138), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove144), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove131), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove122), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove145), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-65693) 2097152, #[(⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove152), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove77), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove87), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove101), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2397717) 67108864, #[(⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove152), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove109), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove110), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove113), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove114), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove117), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove121), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove153), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-65693) 2097152, #[(⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378106, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378358, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove152), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove77), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove79), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove80), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove85), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove86), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove87), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove88), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove93), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove94), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove95), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove96), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove101), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove102), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove103), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove104), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-186527) 4194304, #[(⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120444, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380278, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove76), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove133), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove81), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove111), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove82), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove126), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove83), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove112), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove84), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove134), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove89), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove115), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove90), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove91), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove116), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove92), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove135), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove97), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove119), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove98), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove130), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove99), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove120), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove100), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove136), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove105), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove123), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove106), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove132), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove107), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove124), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows14976.maskMove108)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15040
