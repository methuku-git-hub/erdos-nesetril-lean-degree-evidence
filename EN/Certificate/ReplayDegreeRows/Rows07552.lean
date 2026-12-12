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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07488
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows07552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys9 : List PatternKey := [⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (7071 : ActiveMask 4) ReplayCompact.Counts6.actions143 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (2555 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (2555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (2927 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6891 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6894 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (6907 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (6909 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (7157 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (7157 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39527 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39543 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (41959 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (41959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (42423 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (42423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (42487 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (42487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (43887 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (43887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (43894 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (43894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44025 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44025 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44403 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44403 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44537, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44539, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48053, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 48565, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 48631, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 48758, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 48822, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 48892, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[9]? = some ⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[18]? = some ⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[4]? = some ⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[162]? = some ⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[163]? = some ⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[169]? = some ⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[170]? = some ⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[171]? = some ⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[172]? = some ⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[173]? = some ⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[174]? = some ⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[176]? = some ⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[177]? = some ⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[178]? = some ⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[179]? = some ⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[180]? = some ⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[181]? = some ⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[188]? = some ⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[3]? = some ⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[48]? = some ⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[3]? = some ⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[64]? = some ⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1915[3]? = some ⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[251]? = some ⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[4]? = some ⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[2]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[89]? = some ⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5951, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44537, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 44539, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48053, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 48565, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 48631, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[2]? = some ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[2]? = some ⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 48758, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[2]? = some ⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 48822, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[2]? = some ⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[2]? = some ⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[2]? = some ⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[2]? = some ⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[2]? = some ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[2]? = some ⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[2]? = some ⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 48892, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[2]? = some ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[2]? = some ⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[2]? = some ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[2]? = some ⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-16831) 16777216, #[(⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (1485) 524288, #[(⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1280869) 33554432, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-231301) 16777216, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-421105) 33554432, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove1), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2383357) 67108864, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-680109) 67108864, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2295257) 67108864, #[(⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-3934809) 67108864, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-3894801) 67108864, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove117), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (475805) 16777216, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove100), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-851253) 33554432, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (331655) 67108864, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove117), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (312363) 33554432, #[(⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove60), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove20), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-78587) 16777216, #[(⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-382381) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (target2, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove80), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove84), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07552
