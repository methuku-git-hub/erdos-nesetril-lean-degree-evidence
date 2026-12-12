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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys5 : List PatternKey := [⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK7 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6653 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6653 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6655 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7150 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7151 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (15343 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (15343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (15359 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (15359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39659 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44015 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44015 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44031 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48119 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (59005 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (59005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[101]? = some ⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[8]? = some ⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[9]? = some ⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[10]? = some ⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[11]? = some ⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[82]? = some ⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[175]? = some ⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[176]? = some ⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[177]? = some ⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[178]? = some ⟨6, 1789, 9, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[179]? = some ⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[3]? = some ⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[4]? = some ⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[5]? = some ⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[101]? = some ⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[187]? = some ⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[1]? = some ⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[2]? = some ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[1]? = some ⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[2]? = some ⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-122565) 16777216, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove132), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-122565) 16777216, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2698877) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3582691) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3132489) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-256429) 33554432, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove115), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-256429) 33554432, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3332481) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1100649) 67108864, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-371367) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-372767) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-246519) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove162), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-246519) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1118283) 67108864, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-133723) 16777216, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-471783) 33554432, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11408
