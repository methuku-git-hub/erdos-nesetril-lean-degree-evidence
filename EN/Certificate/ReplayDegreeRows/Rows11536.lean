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

namespace EN.Certificate.ReplayDegreeRows.Rows11536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7151 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (39663 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (39663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44031 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[113]? = some ⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[114]? = some ⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[115]? = some ⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[116]? = some ⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[117]? = some ⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[68]? = some ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[69]? = some ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[75]? = some ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[76]? = some ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[77]? = some ⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[78]? = some ⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[79]? = some ⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[80]? = some ⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[84]? = some ⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[85]? = some ⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[132]? = some ⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[7]? = some ⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[8]? = some ⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[5]? = some ⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[6]? = some ⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[7]? = some ⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[8]? = some ⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[4]? = some ⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[4]? = some ⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (303289) 67108864, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (287519) 67108864, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1048723) 16777216, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove105), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove106), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-141225) 33554432, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-597989) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove106), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove111), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-10073425) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove112), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove111), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-503541) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-570435) 67108864, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-182029) 8388608, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1215539) 67108864, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove103), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-260365) 16777216, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-123087) 33554432, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (1833) 8388608, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-214911) 8388608, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-415905) 16777216, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove101), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-415905) 16777216, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11536
