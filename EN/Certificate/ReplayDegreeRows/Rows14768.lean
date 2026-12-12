module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14592
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39487 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40511 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (41965 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (41965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 42431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (42431 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (42431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (375855 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (375855 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (375871 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (375871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 375907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 377983, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (377983 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (377983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (378107 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (378107 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (378111 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (378111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (378366 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (378366 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (378878 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (378878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (378879 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (378879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5919, 8, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 42431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 375907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 375907, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 377983, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 377983, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 378107, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 378107, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 378366, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[6]? = some ⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-9307) 16777216, #[(⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove188), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove195), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove128), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove174), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove190), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove136), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove182), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove144), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove178), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove184), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove152), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove180), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-386455) 67108864, #[(⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove194), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-375895) 67108864, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove123), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove124), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove126), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove128), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove132), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove136), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove140), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove142), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove143), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove144), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove145), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove148), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove149), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove152), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-82383) 33554432, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove143), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove145), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove149), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-337159) 67108864, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove172), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove173), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove126), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove174), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove175), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove176), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove177), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove142), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove143), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove178), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove179), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove180), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-337159) 67108864, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def row6 : WeightedRow := ⟨mkRat (-337159) 67108864, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41965, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375855, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-82383) 33554432, #[(⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378107, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove143), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove145), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove149), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-238425) 67108864, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove123), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove124), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove126), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove128), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove132), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove136), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove140), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove142), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove144), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove148), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove152), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-840345) 67108864, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-114319) 8388608, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove192), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove173), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove126), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove174), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove175), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove176), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove177), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove142), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove179), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove180), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-114319) 8388608, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-23381) 16777216, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 41965, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375855, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove123), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove193), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove132), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove175), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove190), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove136), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove176), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove183), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove148), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove179), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove184), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove152), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove180), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-840345) 67108864, #[(⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378107, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove141), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-972579) 33554432, #[(⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove123), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove124), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove126), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove128), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove130), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove132), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove134), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove136), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove138), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove140), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove194), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove142), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove144), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove146), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove148), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove150), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove152), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-123317) 16777216, #[(⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 377983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378107, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove191), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove156), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove125), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove157), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove127), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove158), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove129), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove159), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove131), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove160), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove133), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove161), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove135), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove162), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove137), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove163), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove139), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove164), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove194), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove165), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove185), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove166), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove186), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove167), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove147), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove187), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove169), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove151), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove170), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove153), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove171), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14592.maskMove155)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14768
