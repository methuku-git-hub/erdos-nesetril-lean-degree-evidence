module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys8 : List PatternKey := [⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4060 : ActiveMask 4) ReplayCompact.Counts6.actions114 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions114 ReplayCompact.Counts6.actionsOK114 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (6579 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (6579 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7084 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7860 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7860 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (15292 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (15292 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (40562 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (40562 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42478 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44856 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44856 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[48]? = some ⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[49]? = some ⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[50]? = some ⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[53]? = some ⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[54]? = some ⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[27]? = some ⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[28]? = some ⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys510[16]? = some ⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[14]? = some ⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[15]? = some ⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[19]? = some ⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[20]? = some ⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[21]? = some ⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[22]? = some ⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[23]? = some ⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[24]? = some ⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[29]? = some ⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[30]? = some ⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[51]? = some ⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[27]? = some ⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[29]? = some ⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[85]? = some ⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[87]? = some ⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[98]? = some ⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[99]? = some ⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[29]? = some ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[31]? = some ⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[57]? = some ⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[19]? = some ⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[21]? = some ⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[23]? = some ⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[68]? = some ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[69]? = some ⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[74]? = some ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[76]? = some ⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[101]? = some ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[103]? = some ⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[6]? = some ⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[6]? = some ⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[6]? = some ⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[4]? = some ⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[4]? = some ⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-189708922198169912237822891632832401) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-489180618627917735675076092637598675) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove234), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-2369187) 67108864, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (2851937) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove245), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove248), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-383283) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove251), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-3467351) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove252), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove253), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-218409) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-910453) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove237), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove248), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove253), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (984411778329532011585746360687) 10141204801825835211973625643008, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-6872231) 67108864, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (13909001884941460301936767578889) 141976867225561692967630759002112, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (77116835560605828755290873237) 10141204801825835211973625643008, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-674043) 8388608, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (872619) 67108864, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove239), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (68506812525724035623437066355) 1267650600228229401496703205376, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-205123) 33554432, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows08800
