module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskMoves.Rows18048
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (262143 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (262143 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (375791 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (375791 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (376830 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (376830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385023, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (385023 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (385023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (458751 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (458751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (524287 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (524287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sevenTargetsWithImagesOK (1015807 : ActiveMask 5) ReplayCompact.Counts7.images1041 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sevenTargetsWithImagesOK (1048575 : ActiveMask 5) ReplayCompact.Counts7.images1042 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sevenTargetsWithImagesOK_sound (1048575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1042 ReplayCompact.Counts7.imagesOK1042 _ keysOK14⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 113663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[7]? = some ⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 375791, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 376319, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[12]? = some ⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[13]? = some ⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[14]? = some ⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[15]? = some ⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[16]? = some ⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 385023, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 385023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 385023, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[11]? = some ⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[12]? = some ⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[13]? = some ⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[14]? = some ⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[15]? = some ⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[16]? = some ⟨7, 385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[17]? = some ⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[18]? = some ⟨7, 385023, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[19]? = some ⟨7, 385023, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[20]? = some ⟨7, 385023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 385023, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[21]? = some ⟨7, 385023, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 393151, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 458751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 458751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 458751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 458751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[12]? = some ⟨7, 458751, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[13]? = some ⟨7, 458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[14]? = some ⟨7, 458751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[15]? = some ⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[10]? = some ⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[11]? = some ⟨7, 522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 524287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1349337) 33554432, #[(⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove281), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove283), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove245), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove271), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove285), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove277), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove287), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-546785) 16777216, #[(⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove303), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove294), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove272), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove273), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove297), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove295), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove301), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove274), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove253), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove275), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove285), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove277), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove287), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-626125) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove304), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove305), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove242), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove306), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove250), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove252), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove307), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove308), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove290), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove309), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-626125) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-626125) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove304), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove305), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove242), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove306), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove250), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove252), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove307), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove308), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove290), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove309), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-626125) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-407767) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove280), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove281), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove310), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove242), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove311), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove306), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove312), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove285), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove313), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove277), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove308), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove314), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove290), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove309), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove315), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-407767) 67108864, #[(⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 385023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 524287, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1048575, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1102429) 33554432, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove230), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove316), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove245), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove252), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove253), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove317), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove261), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-1102429) 33554432, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-677179) 33554432, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove264), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove265), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove266), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove267), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove316), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove318), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove245), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove271), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove272), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove273), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove274), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove253), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove275), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove317), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove319), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove261), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1107757) 67108864, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove296), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove293), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove266), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove267), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove311), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove245), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove271), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove297), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove295), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove252), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove274), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove253), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove275), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove314), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove261), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-673341) 33554432, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove320), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove268), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove316), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove318), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove311), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove244), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove270), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove245), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove271), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove321), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove317), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove319), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove314), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove261), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-713115) 16777216, #[(⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385023, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 524287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1048575, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove303), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove294), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove272), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove273), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove297), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove295), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove252), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove274), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove253), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove275), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove321), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove276), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove317), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove319), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove314), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove278), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove261), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3333139) 67108864, #[(⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove289), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove231), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove233), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove235), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove237), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove239), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove241), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove243), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove322), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove247), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove249), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove251), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove301), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove323), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove255), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove257), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove259), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove302), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-547185) 16777216, #[(⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385023, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 524287, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1048575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove324), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove292), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove265), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove234), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove293), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove236), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove267), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove238), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove282), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove240), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove269), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove298), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove284), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove299), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove271), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove246), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove294), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove248), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove273), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove300), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove295), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove301), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove275), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove254), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove286), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove256), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove277), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove258), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove288), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove260), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove325), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove262)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18176
