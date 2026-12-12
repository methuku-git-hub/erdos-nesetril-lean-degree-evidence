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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys10 : List PatternKey := [⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (6645 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (6645 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6831 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6894 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39527 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39658 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39658 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39674 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44006 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44025, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48109 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48691 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48691 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (111595 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (111595 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (111981 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (111981 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 113971, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (114029 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (114029 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (114031 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (114031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 114034, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 114036, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (114036 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (114036 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (114037 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (114037 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (114040 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (114040 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114041, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (114041 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (114041 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[101]? = some ⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[196]? = some ⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[198]? = some ⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[201]? = some ⟨5, 223, 2, 6, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[205]? = some ⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[210]? = some ⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[82]? = some ⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[128]? = some ⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 763, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[241]? = some ⟨6, 763, 7, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[103]? = some ⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[151]? = some ⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[51]? = some ⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[78]? = some ⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[79]? = some ⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[80]? = some ⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[81]? = some ⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[82]? = some ⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[83]? = some ⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[87]? = some ⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[88]? = some ⟨6, 1781, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[89]? = some ⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[90]? = some ⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[177]? = some ⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[41]? = some ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[56]? = some ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[104]? = some ⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[49]? = some ⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[22]? = some ⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[176]? = some ⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[284]? = some ⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[126]? = some ⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[33]? = some ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[72]? = some ⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[162]? = some ⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44025, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 111594, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 111981, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 113971, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 114034, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 114036, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 114040, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 114041, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-154033) 4194304, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-443239) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-228019) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-672959) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-469507) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-444929) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-877679) 67108864, #[(⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-184115) 4194304, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-219189) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-4085705) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-4933189) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1821197) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-275401) 33554432, #[(⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-4428793) 67108864, #[(⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-389653) 16777216, #[(⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3146535) 67108864, #[(⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10496
