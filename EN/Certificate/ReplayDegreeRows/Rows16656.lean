module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16512
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (40959 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (40959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48111 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (114159 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (114159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 375779, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 375935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (376062 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (376062 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (376831 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (376831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 378879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (378879 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (378879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (380863 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (380863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (384957 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (384957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (385023 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (385023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (393215 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (393215 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 39935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48639, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48639, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48639, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48639, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48639, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48639, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[12]? = some ⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[13]? = some ⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 375779, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 375935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 375935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 378879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[9]? = some ⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[10]? = some ⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[11]? = some ⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[12]? = some ⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[13]? = some ⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[9]? = some ⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[10]? = some ⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[11]? = some ⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[12]? = some ⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[13]? = some ⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-337117) 67108864, #[(⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove199), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove233), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove239), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove201), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove203), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove242), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove209), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove211), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1086679) 67108864, #[(⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove228), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove229), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove170), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove262), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove201), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove230), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove259), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove186), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove260), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove209), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove222), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-1086679) 67108864, #[(⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-396313) 33554432, #[(⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375779, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove265), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove182), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove217), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove261), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove242), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove259), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove186), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove260), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove209), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove266), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove190), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove264), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove211), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove222), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-468789) 16777216, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove166), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove167), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove233), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove235), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove174), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove175), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove182), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove190), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1598443) 67108864, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove224), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove167), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove239), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove225), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove226), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove175), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove217), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove242), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove221), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1717305) 67108864, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove199), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove233), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove239), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove240), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove241), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove242), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove244), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2066791) 67108864, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove229), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove235), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove225), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove240), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove230), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove218), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2252373) 67108864, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove232), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove174), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove226), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove175), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove241), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove230), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove220), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove190), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove221), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove244), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1188245) 33554432, #[(⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove216), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove182), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove217), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove242), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove218), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove220), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove190), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove221), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove244), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-59233) 67108864, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove166), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove167), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove233), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove235), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove237), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove175), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove182), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove238), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-18001) 2097152, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove224), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove167), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove200), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove225), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove226), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove175), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove217), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove208), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove221), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-692115) 67108864, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove199), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove233), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove200), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove169), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove240), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove241), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove176), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove204), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove177), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove208), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove244), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-75325) 16777216, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove228), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove267), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove235), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove225), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove171), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove240), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove172), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove202), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove173), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove268), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove178), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove227), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove179), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove205), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove180), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove206), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove181), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove269), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove270), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-75325) 16777216, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-49291) 33554432, #[(⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393215, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove215), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove216), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove217), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove183), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove207), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove234), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove208), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove185), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove269), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove236), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove219), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove187), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove243), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove188), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove210), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove189), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove271), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove238), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove221), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove191), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove244), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove192), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove212), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove193), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove270), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove194), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove195), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove213), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove214), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove197)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16656
