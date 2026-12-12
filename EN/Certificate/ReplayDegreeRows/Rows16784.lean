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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (41983 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (41983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (114166 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (114166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 378367, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 378879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (378879 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (378879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 380799, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 380927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (425983 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (425983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[14]? = some ⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[8]? = some ⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 120575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[12]? = some ⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[13]? = some ⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 376039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 378367, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 378367, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 378367, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 378367, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 378879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 378879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 380799, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 380799, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[12]? = some ⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[13]? = some ⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[14]? = some ⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[15]? = some ⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[16]? = some ⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 380927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[9]? = some ⟨7, 380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1249103) 67108864, #[(⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove159), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove160), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove152), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove161), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove162), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove156), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3632295) 67108864, #[(⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove150), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove164), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove155), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove162), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove156), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove165), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove157), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-405299) 16777216, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove150), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove101), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-696015) 33554432, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove150), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove151), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove152), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove155), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove156), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove157), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-28217) 2097152, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove172), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-28217) 2097152, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove172), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-376383) 33554432, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove172), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove173), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove161), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove165), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove157), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-376383) 33554432, #[(⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove172), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove173), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove161), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove165), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove157), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1236889) 33554432, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove150), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove101), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove166), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove167), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove168), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove169), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2523357) 67108864, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove150), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove151), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove152), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove153), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove155), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove171), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove167), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove174), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove169), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-649069) 67108864, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2352869) 67108864, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove159), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove160), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove152), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove161), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove170), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove166), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove171), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove167), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-2352869) 67108864, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-649069) 67108864, #[(⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-23995) 8388608, #[(⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove100), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-23995) 8388608, #[(⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378367, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378879, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16784
