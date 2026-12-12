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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys6 : List PatternKey := [⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (39409 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (39409 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39920 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39920 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[98]? = some ⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[100]? = some ⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[103]? = some ⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[108]? = some ⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys639[38]? = some ⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[52]? = some ⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[75]? = some ⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[137]? = some ⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[150]? = some ⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[101]? = some ⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[107]? = some ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[87]? = some ⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[92]? = some ⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[4]? = some ⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (82943) 8388608, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove282), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove283), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (82943) 8388608, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-4007027) 67108864, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1787959) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove185), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove285), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove286), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1366395) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove201), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-28855) 8388608, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove287), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove288), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove285), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-28855) 8388608, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1212135) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove289), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove281), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (197041) 16777216, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-101719) 8388608, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (3449) 2097152, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove290), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (3449) 2097152, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-122555) 16777216, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove291), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (71945) 67108864, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3092697) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-422017) 8388608, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13968
