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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (4060 : ActiveMask 4) ReplayCompact.Counts6.actions114 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions114 ReplayCompact.Counts6.actionsOK114 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (8191 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (8191 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15292 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15292 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (32700 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (32700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (45055 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (128956 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (128956 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (128957 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (128957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (131004 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (131004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (259903 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (259903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[8]? = some ⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[9]? = some ⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[10]? = some ⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[11]? = some ⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[4]? = some ⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[5]? = some ⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-962929) 67108864, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove0), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove1), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove2), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove9), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove10), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove14), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1145481) 67108864, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16383, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove34), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove3), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove35), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove4), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove38), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove11), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove39), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove12), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove43), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-60869) 8388608, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove50), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove51), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove5), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove52), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove6), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove36), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove7), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove37), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove8), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove53), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove13), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove54), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove14), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove15), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove41), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove16), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-60869) 8388608, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1485571) 67108864, #[(⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 122879, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128957, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove33), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove59), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove17), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove60), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove18), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove42), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove43), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove20), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove55), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove21), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove56), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove22), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove44), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove23), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove45), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove24), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove61), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove25), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove62), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove26), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove46), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove27), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove47), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove28), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove57), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove29), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove58), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove30), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove48), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove31), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove49), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-181242991571855276552089696595439811) 12144133315005644969679264602004652032, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove100), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove103), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove105), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove107), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove109), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove111), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove113), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove117), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove119), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove121), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove123), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove125), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove129), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-22297123904851784394552440206421387) 6072066657502822484839632301002326016, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove133), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove134), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove135), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove136), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove137), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove139), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove140), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove141), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove142), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove143), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove144), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove145), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove146), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove147), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove148), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove149), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-246433) 67108864, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1001555) 67108864, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove100), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove101), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove103), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove105), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove107), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove109), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove111), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove113), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove117), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove119), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove121), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove123), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove125), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove129), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-246433) 67108864, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove133), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove134), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove135), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove136), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove137), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove139), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove140), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove141), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove142), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove143), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove144), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove145), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove146), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove147), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove148), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove149), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-246433) 67108864, #[(⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61372, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 131004, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-619510909768681504751366450859162041) 13856374333745918986868891555570122752, #[(⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove150), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove101), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove103), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove105), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove109), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove113), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove115), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove117), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove119), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove121), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove125), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove127), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove129), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove131), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1082025199780500264158898256139844295) 13856374333745918986868891555570122752, #[(⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove151), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove134), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove102), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove135), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove104), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove136), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove152), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove110), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove112), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove140), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove141), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove142), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove118), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove143), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove120), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove144), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove145), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove146), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove126), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove153), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove128), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove148), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove149), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-5240441) 67108864, #[(⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (133019206025689983377534882709340333) 2309395722290986497811481925928353792, #[(⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove154), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove155), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove105), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove136), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove106), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove156), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove108), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove157), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove113), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove140), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove114), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove158), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove115), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove141), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove116), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove159), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove121), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove144), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove122), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove160), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove145), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove124), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove161), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove129), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove148), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove130), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove162), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove131), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove149), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13632.maskMove132)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (60397) 1048576, #[(⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128956, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131004, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32700, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131004, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13728
