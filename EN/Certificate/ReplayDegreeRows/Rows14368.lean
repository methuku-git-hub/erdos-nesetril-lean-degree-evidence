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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK3 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (39415 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (39415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (39918 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (39918 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (375791 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (375791 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (375855 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (375855 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (376047 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (376047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (376058 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (376058 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (376310 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (376310 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (376311 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (376311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[2]? = some ⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[3]? = some ⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[5]? = some ⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[8]? = some ⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[2]? = some ⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[100]? = some ⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[5]? = some ⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[5]? = some ⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[5]? = some ⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[5]? = some ⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-624185) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-224675) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1059649) 67108864, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-446357) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-446357) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-59551) 16777216, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove273), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (151253) 67108864, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-197817) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-294527) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove240), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-294527) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-723657) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-110735) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-214933) 33554432, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-123805) 16777216, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove243), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-123805) 16777216, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-138705) 33554432, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14368
