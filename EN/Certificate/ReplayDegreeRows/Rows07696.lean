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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07680
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows07696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys8 : List PatternKey := [⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (6142 : ActiveMask 4) ReplayCompact.Counts6.actions139 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (2558 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (2558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (3054 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (3054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (3070 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (3070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6893 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6909 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (39533 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (39533 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (39549 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (39678 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39926 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39934 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (41966 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (41966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (41982 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (41982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (42430 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (42430 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (42492 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (42492 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (43901 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44026 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (44540 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48572 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48573 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48636 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48636 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48701 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48701 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[53]? = some ⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[54]? = some ⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[55]? = some ⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[56]? = some ⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[57]? = some ⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[8]? = some ⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[9]? = some ⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[14]? = some ⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[15]? = some ⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[16]? = some ⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[17]? = some ⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[18]? = some ⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[19]? = some ⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[24]? = some ⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[25]? = some ⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[26]? = some ⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[129]? = some ⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[17]? = some ⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[39]? = some ⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[113]? = some ⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1788[26]? = some ⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[20]? = some ⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[76]? = some ⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[242]? = some ⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[305]? = some ⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[65]? = some ⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[62]? = some ⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[143]? = some ⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[4]? = some ⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[4]? = some ⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[3]? = some ⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[4]? = some ⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[3]? = some ⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[4]? = some ⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[3]? = some ⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[4]? = some ⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-8454095) 67108864, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1535287) 33554432, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2733685) 67108864, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-490569) 16777216, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-673697) 16777216, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1764239) 67108864, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-425951) 33554432, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1808081) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-513543) 8388608, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-536353) 33554432, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2198803) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-4910825) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-418415) 8388608, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (25587) 33554432, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (48529) 8388608, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (2122559) 67108864, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07696
