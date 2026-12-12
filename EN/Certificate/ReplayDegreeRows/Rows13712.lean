module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13632
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[7]? = some ⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[7]? = some ⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-521901) 67108864, #[(⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove50), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove51), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove52), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-521901) 67108864, #[(⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-775711) 67108864, #[(⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122879, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove59), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove60), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove43), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-29647) 1048576, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove1), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-482427) 16777216, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove63), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove2), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove35), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove52), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove65), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove60), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove66), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1814307) 67108864, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove34), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove35), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove38), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove66), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1468755) 67108864, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove51), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove52), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1684873) 67108864, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove69), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove65), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove38), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-209565) 8388608, #[(⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove59), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove60), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove66), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (35247) 67108864, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove1), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove2), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (35247) 67108864, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (170013) 67108864, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove34), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove35), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove38), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove43), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-301451) 67108864, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove51), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove52), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (511) 16777216, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove69), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove65), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove38), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove73), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (26999) 33554432, #[(⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove59), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove60), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove43), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-962929) 67108864, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove1), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove2), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove14), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows13712
