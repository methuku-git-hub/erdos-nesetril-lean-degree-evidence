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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys9 : List PatternKey := [⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5919 : ActiveMask 4) ReplayCompact.Counts6.actions127 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions127 ReplayCompact.Counts6.actionsOK127 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39409 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39409 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39411 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39471 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39920, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39920 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39920 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39921 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39921 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39922 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (113656 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (113656 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (375843 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (375843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (375847 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (375847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (375907 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (375907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (375909 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (375909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (375932 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (375932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (375933 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (375933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (376043 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (376043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (376047 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (376047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (376057 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (376057 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[132]? = some ⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[136]? = some ⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys191[140]? = some ⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[192]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[194]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[198]? = some ⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[202]? = some ⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys639[48]? = some ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[30]? = some ⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys759[59]? = some ⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[101]? = some ⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[163]? = some ⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[176]? = some ⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[184]? = some ⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[62]? = some ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[127]? = some ⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[155]? = some ⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[169]? = some ⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[104]? = some ⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[124]? = some ⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[101]? = some ⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[192]? = some ⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39920, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39920, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1310341) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-112129) 33554432, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove113), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (648263) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove124), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove141), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove135), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (648263) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-493911) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (97553) 16777216, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-146321) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-156247) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove131), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove118), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove139), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-156247) 67108864, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-670895) 33554432, #[(⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove139), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove142), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-413737) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove143), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove151), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-351673) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove159), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove163), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove144), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-102599) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove167), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove160), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove169), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove164), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove145), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove146), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove153), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove154), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-61441) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove171), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove172), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove161), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove168), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove162), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove173), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove165), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove170), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove166), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove147), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove148), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove149), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove150), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove155), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove156), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove157), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-61441) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-394249) 67108864, #[(⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove174), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove175), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove176), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove177), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove178), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove179), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove180), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove181), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove182), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove183), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove184), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove185), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove186), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove187), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove188), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove189), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove190), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove191), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove192), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove193), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove194), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove195), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove196), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove197), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove198), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove199), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove200), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove201), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove202), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove203), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove204), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove205), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14080
