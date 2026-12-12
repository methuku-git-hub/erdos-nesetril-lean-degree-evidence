module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys10 : List PatternKey := [⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39409 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39409 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (39920 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (39920 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[21]? = some ⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[26]? = some ⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[42]? = some ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[44]? = some ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys63[46]? = some ⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[50]? = some ⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[52]? = some ⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[54]? = some ⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[55]? = some ⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[59]? = some ⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[64]? = some ⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[72]? = some ⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[76]? = some ⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[80]? = some ⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[131]? = some ⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[18]? = some ⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[52]? = some ⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[56]? = some ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[85]? = some ⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[129]? = some ⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[138]? = some ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[142]? = some ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[172]? = some ⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[184]? = some ⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[16]? = some ⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[27]? = some ⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[34]? = some ⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[48]? = some ⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[51]? = some ⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[55]? = some ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[99]? = some ⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[12]? = some ⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[23]? = some ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys639[17]? = some ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[6]? = some ⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[42]? = some ⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[58]? = some ⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[26]? = some ⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[72]? = some ⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[93]? = some ⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[28]? = some ⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[35]? = some ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[81]? = some ⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[25]? = some ⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[31]? = some ⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[68]? = some ⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-660113) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove1), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2847295) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove10), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1106493) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (74639) 16777216, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-48199) 8388608, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove113), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-42695) 8388608, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove114), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-356961) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove44), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-68427) 4194304, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (77835) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (652375) 67108864, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-60295) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove118), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (90851) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove104), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-42969) 4194304, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2362449) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove119), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove121), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1108635) 4194304, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove122), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove121), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (150831) 8388608, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove123), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14032
