module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13440
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 122751, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 128959, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 131007, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 8191, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 15343, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 59391, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 61311, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 120703, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[7]? = some ⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[8]? = some ⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[9]? = some ⟨7, 120703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 122747, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 122751, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 122751, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 122751, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 122751, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[7]? = some ⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[8]? = some ⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[9]? = some ⟨7, 122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 128959, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 128959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[6]? = some ⟨7, 128959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 131007, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[5]? = some ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[6]? = some ⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-826277) 67108864, #[(⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove231), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove232), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove227), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove233), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove240), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove241), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-530735) 67108864, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove173), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove174), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove175), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove177), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove181), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-620565) 67108864, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove236), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove174), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove207), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove224), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove237), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove226), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove232), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-851043) 67108864, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove206), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove175), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove207), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove208), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove210), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-72039) 16777216, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove222), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove223), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove177), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove224), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove208), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove225), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove226), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove227), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-72039) 16777216, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-629633) 67108864, #[(⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove231), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove232), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove227), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove233), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-159457) 16777216, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove172), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove173), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove174), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove175), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove177), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove181), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-159457) 16777216, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-6947) 2097152, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove206), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove175), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove207), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove208), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove210), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-875555) 67108864, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove223), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove177), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove224), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove208), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove225), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove227), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-392617) 67108864, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove242), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove181), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove237), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove210), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove225), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove226), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove186), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove233), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-366023) 67108864, #[(⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove231), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove232), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove191), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove227), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove233), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove229), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-879597) 33554432, #[(⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove173), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove174), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove243), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove177), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove181), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove185), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove235), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove189), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove244), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove193), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove197), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-966681) 33554432, #[(⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove236), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove174), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove207), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove224), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove178), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove237), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove182), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove226), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove235), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove232), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove190), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove228), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove194), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove234), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove198), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove230), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove202), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1496001) 67108864, #[(⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove205), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove206), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove243), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove207), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove176), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove208), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove179), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove180), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove210), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove183), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove211), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove184), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove212), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove187), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove213), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove188), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove214), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove244), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove215), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove192), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove216), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove195), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove217), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove196), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove218), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove199), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove219), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove200), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove220), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove203), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove221), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows13440.maskMove204)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows13600
