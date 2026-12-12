module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10752
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys5 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39655 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (39662 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (39662 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39671 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39671 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44007 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48045 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48061, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48111 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48755 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48755 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (111595 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (111595 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 111979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (114031 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (114031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (114159 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (114159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (114166 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (114166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (114167 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (114167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (114168 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (114168 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[4]? = some ⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[5]? = some ⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[6]? = some ⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[9]? = some ⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[3]? = some ⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[2]? = some ⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[107]? = some ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[108]? = some ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[109]? = some ⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[114]? = some ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[115]? = some ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[116]? = some ⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[117]? = some ⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[118]? = some ⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[119]? = some ⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[123]? = some ⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[124]? = some ⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[125]? = some ⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[3]? = some ⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[4]? = some ⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 44015, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48061, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[4]? = some ⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 111595, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[4]? = some ⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[4]? = some ⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 111979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[4]? = some ⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[4]? = some ⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[4]? = some ⟨7, 114038, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[3]? = some ⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[4]? = some ⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[3]? = some ⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[4]? = some ⟨7, 114170, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[4]? = some ⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-41883) 2097152, #[(⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove128), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove129), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-50537) 4194304, #[(⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-645941) 16777216, #[(⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove129), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-980199) 67108864, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1773387) 67108864, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-508625) 33554432, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-388125) 16777216, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-890111) 67108864, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1033277) 67108864, #[(⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-206605) 33554432, #[(⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove130), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-306165) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove125), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove131), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove130), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-306165) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2505695) 67108864, #[(⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove131), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove130), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (20831) 33554432, #[(⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-89257) 33554432, #[(⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (44255) 67108864, #[(⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove50), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10896
