module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16896
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (111989 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (111989 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (120570 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (120570 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (122748 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (122748 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (380275 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (380275 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (380796 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (380796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (384697 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (384697 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (384764 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (384764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (454463 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (454463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[9]? = some ⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[10]? = some ⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[11]? = some ⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[12]? = some ⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[7]? = some ⟨7, 44924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[8]? = some ⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[9]? = some ⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[10]? = some ⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[11]? = some ⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[8]? = some ⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[9]? = some ⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[10]? = some ⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[11]? = some ⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[12]? = some ⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[13]? = some ⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[12]? = some ⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[13]? = some ⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[14]? = some ⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[15]? = some ⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[16]? = some ⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[17]? = some ⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[18]? = some ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[19]? = some ⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[20]? = some ⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[21]? = some ⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[22]? = some ⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[23]? = some ⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[12]? = some ⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[13]? = some ⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[10]? = some ⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[11]? = some ⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[12]? = some ⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[13]? = some ⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (128945) 8388608, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove0), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove1), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove9), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove17), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove19), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove25), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (573465) 33554432, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove33), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove37), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove41), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (385867) 33554432, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove50), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove37), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove51), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove9), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove52), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove54), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove25), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (128945) 8388608, #[(⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove0), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove1), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove9), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove17), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove19), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove25), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (139999) 67108864, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove33), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove37), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove41), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove58), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (204431) 16777216, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove59), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove60), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove62), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove63), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove19), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (204431) 16777216, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove59), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove60), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove62), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove63), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove19), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (254635) 16777216, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove59), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove65), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove52), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove66), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove67), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (254635) 16777216, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove59), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove65), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove52), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove66), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove67), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2108819) 33554432, #[(⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380275, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122748, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120570, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384697, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61308, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove68), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove41), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove63), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove17), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove19), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove66), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove23), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove69), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove25), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove58), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove67), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove30), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-848805) 33554432, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove33), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove37), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove70), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (560455) 67108864, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove60), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove34), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove51), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove71), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove72), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove73), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove74), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (462881) 33554432, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove1), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove2), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove3), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove4), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove9), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove75), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove72), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove73), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove76), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove74), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove70), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (320009) 33554432, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove65), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove35), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove61), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove36), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove5), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove6), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove52), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove66), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove73), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove70), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (93843) 33554432, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove77), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove37), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove51), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove38), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove9), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove10), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove11), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove12), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove52), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove39), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove53), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove40), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove13), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove15), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove16), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove76), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove74), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove70), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (46587) 4194304, #[(⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380275, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384697, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove49), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove68), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove41), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove71), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove42), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove75), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove18), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove72), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove20), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove66), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove43), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove64), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove44), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove22), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove73), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove45), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove55), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove46), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove76), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove26), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove74), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove28), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove47), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove57), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove48), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove29), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove70), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows16896.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16896
