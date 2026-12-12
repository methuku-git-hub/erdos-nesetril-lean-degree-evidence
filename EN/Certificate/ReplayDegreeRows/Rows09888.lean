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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys8 : List PatternKey := [⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (6583 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (6583 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (6893 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (6893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7085 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (7086 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (7086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (7095 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7101 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7102 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (15277 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (15277 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (15279 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (15279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48047 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (111982 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (111982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (111990 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (111990 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (112110 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (112110 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (112111 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (112111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (112118 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (112118 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (112122 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (112122 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[25]? = some ⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[26]? = some ⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[27]? = some ⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[30]? = some ⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[34]? = some ⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[10]? = some ⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[121]? = some ⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[8]? = some ⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[14]? = some ⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[15]? = some ⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[16]? = some ⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[17]? = some ⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[18]? = some ⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[21]? = some ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[22]? = some ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[23]? = some ⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[24]? = some ⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[25]? = some ⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[26]? = some ⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[30]? = some ⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[33]? = some ⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1788[83]? = some ⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[10]? = some ⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[12]? = some ⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[234]? = some ⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[236]? = some ⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[49]? = some ⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[84]? = some ⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[86]? = some ⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[3]? = some ⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[3]? = some ⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[3]? = some ⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1708443) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1306471) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-824121) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-646233) 33554432, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-255867) 33554432, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (499955) 33554432, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-442361) 16777216, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (85457) 33554432, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2731967) 67108864, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-3935321) 67108864, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-43007) 1048576, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (499035) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (706765) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (331507) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (1131287) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-654003) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows09888
