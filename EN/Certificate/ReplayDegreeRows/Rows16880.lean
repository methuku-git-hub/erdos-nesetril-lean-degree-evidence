module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (43839 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (61247 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (61247 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (111989 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (111989 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (120570 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (120570 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (122617 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (122617 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (122748 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (122748 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (380275 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (380275 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380406, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (380406 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (380406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (380735 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (380735 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (380796 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (380796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (384697 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (384697 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (384699 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (384699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (384703 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (384703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (384764 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (384764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (452606 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (452606 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (452607 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (452607 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (454463 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (454463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[7]? = some ⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 122617, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 122687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380406, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 380406, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[6]? = some ⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[7]? = some ⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[8]? = some ⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[6]? = some ⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[7]? = some ⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[8]? = some ⟨7, 384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-163551) 16777216, #[(⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove271), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove234), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-172961) 16777216, #[(⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove271), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove262), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove234), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove275), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove266), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove274), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove263), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove276), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove270), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1466343) 33554432, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove200), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove266), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove216), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove289), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove290), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove291), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove292), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1645507) 33554432, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove234), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove205), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove293), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove292), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-13463) 524288, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove249), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove273), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove274), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove294), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove289), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove284), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove291), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-13463) 524288, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove249), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove273), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove274), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove294), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove289), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove284), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove291), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove243), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove223), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2376851) 67108864, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove257), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove273), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove275), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove266), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove274), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove293), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove292), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2376851) 67108864, #[(⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove248), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove257), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove273), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove275), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove266), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove274), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove267), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove293), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove292), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1047285) 33554432, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove200), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove202), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove295), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove208), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove265), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove216), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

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
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-440015) 16777216, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove261), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove297), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove295), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove298), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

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
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-440015) 16777216, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove261), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove232), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove201), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove233), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove203), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove297), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove295), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove236), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove209), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove237), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove211), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove298), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2041581) 67108864, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove261), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove262), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove297), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove295), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove258), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove263), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove298), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2041581) 67108864, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove261), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove262), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove204), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove297), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove295), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove250), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove206), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove235), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove207), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove258), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove212), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove238), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove213), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove252), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove214), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove239), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove215), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove263), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove298), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-544069) 33554432, #[(⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61247, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380406, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384699, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 452606, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452607, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove199), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove264), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove216), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove240), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove217), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove253), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove218), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove241), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove219), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove263), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove220), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove242), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove221), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove254), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove222), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove298), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove296), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove259), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove224), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove244), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove225), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove255), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove226), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove272), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove269), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove260), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove228), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove246), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove229), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove256), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove230), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove247), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove231)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (573465) 33554432, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove299), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove300), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove301), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove302), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove303), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove304), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove305), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove306), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove307), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove308), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove309), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove310), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove311), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove312), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove313), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove314), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove315), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove316), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove317), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove318), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove319), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove320), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove321), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove322), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove323), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove324), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove325), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove326), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove327), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove328), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove329), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove330), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove331)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-231737) 33554432, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove332), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove333), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove301), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove334), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove303), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove335), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove305), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove336), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove307), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove337), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove309), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove338), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove311), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove339), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove313), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove340), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove315), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove341), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove317), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove342), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove319), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove343), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove321), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove344), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove323), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove345), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove325), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove346), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove327), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove347), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove329), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove348), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove331)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16880
