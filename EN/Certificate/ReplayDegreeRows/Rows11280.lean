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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys4 : List PatternKey := [⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (6653 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (6653 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7150 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (39659 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (39659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (59005 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (59005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 113979, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 114042, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 114043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 114044, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 114045, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 114170, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[114]? = some ⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[115]? = some ⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[116]? = some ⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[117]? = some ⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[119]? = some ⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[58]? = some ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[81]? = some ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[82]? = some ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[88]? = some ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[89]? = some ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[90]? = some ⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[91]? = some ⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[92]? = some ⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[93]? = some ⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[97]? = some ⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[98]? = some ⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[99]? = some ⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[194]? = some ⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[195]? = some ⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[196]? = some ⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[197]? = some ⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 61177, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 113979, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[4]? = some ⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 114042, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[4]? = some ⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 114043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[4]? = some ⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 114044, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[4]? = some ⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 114045, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[4]? = some ⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 114170, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[4]? = some ⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[4]? = some ⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-541971) 33554432, #[(⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1237559) 67108864, #[(⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-5184117) 67108864, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove231), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove232), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove234), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove235), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove236), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1358043) 67108864, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove237), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove232), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove234), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove236), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-46065) 4194304, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove235), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove236), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1145465) 16777216, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove238), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove237), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove234), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove235), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove236), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-555305) 67108864, #[(⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove239), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove233), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove234), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-854877) 33554432, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1057447) 33554432, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-754627) 16777216, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-157555) 8388608, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1654841) 67108864, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove230), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (241663) 33554432, #[(⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove230), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-572807) 16777216, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-243587) 16777216, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2244483) 67108864, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11280
