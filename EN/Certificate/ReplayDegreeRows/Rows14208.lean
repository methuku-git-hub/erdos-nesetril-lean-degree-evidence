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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys5 : List PatternKey := [⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (39411 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (39411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39535 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39662 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39662 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (42479 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (42479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48112, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48112 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (113643 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (113643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (120443 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (120443 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (120699 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (120699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (375779 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (375779 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (375783 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (375783 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (375847 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (375847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (375917 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (375917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (376043 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (376043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (376047 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (376047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (376056 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (376056 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (376057 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (376057 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (376058 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (376058 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (376062 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (376062 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[51]? = some ⟨5, 255, 0, 7, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[53]? = some ⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[57]? = some ⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[63]? = some ⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[65]? = some ⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[68]? = some ⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[72]? = some ⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[77]? = some ⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[40]? = some ⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[46]? = some ⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[157]? = some ⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[17]? = some ⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[21]? = some ⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[2]? = some ⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[76]? = some ⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[142]? = some ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[2]? = some ⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[55]? = some ⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[69]? = some ⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[147]? = some ⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[166]? = some ⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48112, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-440951) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -4), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-653737) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove17), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove20), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-653737) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (27713) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove26), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove20), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (27713) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-372223) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-145561) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove64), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-145561) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-998513) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove81), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-998513) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-395463) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1512655) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-413781) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-461335) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove97), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-554203) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2279) 524288, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove99), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14208
