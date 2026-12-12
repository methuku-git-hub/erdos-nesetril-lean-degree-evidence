module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (39918 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (39918 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (375791 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (375791 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (375855 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (375855 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (376047 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (376047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (376058 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (376058 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (376310 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (376310 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (376311 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (376311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-367569) 67108864, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-66817) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-330089) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-10703) 4194304, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove271), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-308937) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove271), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1599487) 67108864, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove272), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def row8 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1179151) 67108864, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-198573) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-772431) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (2221) 33554432, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove243), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (2221) 33554432, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (255747) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (10805) 4194304, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows14352
