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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (41983 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (41983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (43839 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (61247 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (61247 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (114166 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (114166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (122617 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (122617 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 376039, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (378879 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (378879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (380406 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (380406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (380735 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (380735 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (384699 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (384699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (384703 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (384703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (425983 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (425983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (452606 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (452606 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (452607 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (452607 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 120447, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 122617, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 122687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 376039, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 380406, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 380406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 380406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 384699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-155919) 67108864, #[(⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove159), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove160), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove152), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove161), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove154), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove170), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove166), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove171), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove167), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove163), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove158), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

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
  replayPatternAt 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-939933) 67108864, #[(⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-830973) 67108864, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove100), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove101), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-830973) 67108864, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-188965) 16777216, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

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
  replayPatternAt 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-188965) 16777216, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-188965) 16777216, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-188965) 16777216, #[(⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-513997) 33554432, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove200), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove216), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-580155) 67108864, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove234), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-374617) 33554432, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove249), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove251), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove253), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-374617) 33554432, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove249), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove251), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove253), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-321869) 33554432, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove257), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove251), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove258), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove259), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-321869) 33554432, #[(⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove257), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove251), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove258), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove259), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-318347) 33554432, #[(⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove200), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove210), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove216), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (72565) 67108864, #[(⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove261), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove234), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove245), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove227), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16832
