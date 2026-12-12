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
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows13936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys6 : List PatternKey := [⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (16383 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (16383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (32767 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (32767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39409 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39409 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (65535 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (65535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (128891 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (128891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (131071 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (131071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (259963 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (259963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (262143 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (262143 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 375843, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[87]? = some ⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[89]? = some ⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[93]? = some ⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys639[29]? = some ⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[65]? = some ⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[131]? = some ⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[95]? = some ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[82]? = some ⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[5]? = some ⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[6]? = some ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[5]? = some ⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[6]? = some ⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[4]? = some ⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[5]? = some ⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[6]? = some ⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[7]? = some ⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[8]? = some ⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[4]? = some ⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[5]? = some ⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[6]? = some ⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[7]? = some ⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[8]? = some ⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 375843, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (227383) 67108864, #[(⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove164), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove165), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove161), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove110), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove138), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove112), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove154), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove141), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove166), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove126), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove146), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove128), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove158), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove149), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-516249) 33554432, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove169), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove170), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove171), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove172), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove173), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-516249) 33554432, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove169), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove101), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove102), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove109), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove170), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove171), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove172), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove173), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-968553) 67108864, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15359, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 32767, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove134), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove103), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove174), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove175), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove111), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove139), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove171), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove176), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove177), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove178), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove173), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove179), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1272187) 67108864, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove169), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove180), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove176), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove181), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove179), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1272187) 67108864, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove169), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove151), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove105), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove152), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove106), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove136), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove137), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove108), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove153), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove113), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove180), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove114), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove176), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove116), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove181), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove179), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-555755) 33554432, #[(⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61439, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131071, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259963, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 262143, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove133), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove168), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove117), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove182), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove118), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove142), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove119), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove177), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove120), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove155), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove156), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove122), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove145), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove124), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove183), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove125), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove163), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove172), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove178), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove127), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove147), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove173), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove129), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove181), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove130), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove148), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove131), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove179), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove132)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3238773) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove185), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove189), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (37523) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -3), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove201), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-405971) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove209), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove210), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-405971) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def row11 : WeightedRow := ⟨mkRat (-405971) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3449813) 67108864, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-19185) 33554432, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-70831) 67108864, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove263), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-70831) 67108864, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13936
