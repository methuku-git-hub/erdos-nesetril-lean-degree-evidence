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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 375933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (376830 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (376830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (378878 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (378878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (380797 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (380797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (384958 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (384958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 39934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 48047, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 375933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[8]? = some ⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[9]? = some ⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[9]? = some ⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1192781) 67108864, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove68), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove69), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove72), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove76), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove84), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-674643) 67108864, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove100), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove69), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove101), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove102), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove104), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove106), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove108), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove112), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-589601) 67108864, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove131), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove116), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove101), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove117), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove118), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove120), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-589601) 67108864, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-797959) 67108864, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove132), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove76), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove104), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove118), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove126), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove106), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove130), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove112), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove128), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-424169) 33554432, #[(⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove129), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove84), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove108), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove120), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove127), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove130), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove112), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove128), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1058475) 33554432, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove68), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove69), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove72), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove76), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove84), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-676253) 67108864, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove100), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove69), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove101), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove102), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove104), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove106), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove108), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove112), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-105371) 8388608, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove116), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove101), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove117), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove118), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-439391) 33554432, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove124), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove125), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove72), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove102), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove117), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove126), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove106), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove127), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove128), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-439391) 33554432, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-444883) 33554432, #[(⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove129), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove84), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove108), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove120), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove127), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove130), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove112), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove128), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (10811) 67108864, #[(⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove133), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove68), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove69), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove72), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove76), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove77), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove84), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove85), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove92), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove93), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (10811) 67108864, #[(⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378878, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-120787) 4194304, #[(⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove67), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove116), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove70), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove101), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove71), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove117), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove118), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove78), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove105), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove79), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove120), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove86), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove109), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove87), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove122), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove94), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove113), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove95), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-183671) 67108864, #[(⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48047, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove124), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove125), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove72), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove102), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove73), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove117), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove74), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove103), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove75), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove126), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove80), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove106), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove81), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove119), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove82), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove107), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove83), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove127), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove88), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove110), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove89), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove121), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove90), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove111), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove91), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove128), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove96), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove114), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove97), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove123), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove98), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove115), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows16512.maskMove99)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16528
