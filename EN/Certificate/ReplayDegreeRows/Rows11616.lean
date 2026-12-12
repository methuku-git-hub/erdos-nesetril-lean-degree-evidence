module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7151 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44031 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[110]? = some ⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 0, 2, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[111]? = some ⟨5, 511, 2, 6, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[115]? = some ⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[78]? = some ⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[124]? = some ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[125]? = some ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[126]? = some ⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[127]? = some ⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[128]? = some ⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[131]? = some ⟨6, 1791, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[132]? = some ⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[133]? = some ⟨6, 1791, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 6655, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 15343, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 39663, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48047, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1894241) 67108864, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-177693) 67108864, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-177693) 67108864, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-19731) 33554432, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-4273) 33554432, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-4229) 262144, #[(⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove80), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-917263) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1791, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove106), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove111), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-174447) 16777216, #[(⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove127), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-174447) 16777216, #[(⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove127), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-370651) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove127), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-370651) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove127), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (130827) 33554432, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove128), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove129), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove130), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove131), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove132), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove133), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove134), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove135), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-55565) 67108864, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove136), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove137), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove130), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove138), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove134), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-55565) 67108864, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove136), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove137), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove130), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove138), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove134), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (183029) 33554432, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove136), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove139), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove131), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove135), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (183029) 33554432, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove136), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove139), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove131), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove140), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove135), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11616
