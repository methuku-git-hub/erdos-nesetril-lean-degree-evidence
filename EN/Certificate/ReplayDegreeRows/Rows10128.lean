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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys4 : List PatternKey := [⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (6591 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (6591 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (15279 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (15279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (43887 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (43887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (43903 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (58935 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (58935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (58943 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (58943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (111998 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (111998 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[93]? = some ⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[94]? = some ⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[95]? = some ⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[37]? = some ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[38]? = some ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[41]? = some ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[42]? = some ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[43]? = some ⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[44]? = some ⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[49]? = some ⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[44]? = some ⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[172]? = some ⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[171]? = some ⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[218]? = some ⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1742687) 67108864, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (16749) 33554432, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-211277) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-552955) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-211277) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-552955) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2197807) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-160337) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-94167) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-5) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-94167) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-5) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10128
