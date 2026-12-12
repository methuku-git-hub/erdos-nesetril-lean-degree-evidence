module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39409 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39409 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (39920 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (39920 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 39534, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove263), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def row2 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1004237) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (212909) 33554432, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (6845) 2097152, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1731947) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (271933) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove282), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove283), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (271933) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-3128179) 33554432, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (2063629) 67108864, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-39747) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-25801) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove290), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-25801) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (31543) 16777216, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove291), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (138107) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13984
