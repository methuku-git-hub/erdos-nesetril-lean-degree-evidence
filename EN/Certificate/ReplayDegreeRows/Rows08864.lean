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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys9 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (6579 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (6579 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7084 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (7860 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (7860 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (15292 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (15292 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (40562 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (40562 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (42478 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (42478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44856 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44856 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[2]? = some ⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[3]? = some ⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[5]? = some ⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[2]? = some ⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys511[1]? = some ⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[56]? = some ⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[57]? = some ⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[58]? = some ⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[59]? = some ⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[60]? = some ⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[61]? = some ⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[63]? = some ⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[64]? = some ⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[65]? = some ⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[66]? = some ⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[1]? = some ⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[3]? = some ⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[1]? = some ⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[3]? = some ⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[1]? = some ⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[2]? = some ⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[1]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[2]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[1]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[2]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[4]? = some ⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1276943988625270215799404406371725) 15333501660360662840504121972228096, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2035) 32768, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove63), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (663060650211167519961956844018623) 15333501660360662840504121972228096, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-4532281) 33554432, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (904778197571770092092597243272963) 7666750830180331420252060986114048, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (14243433) 67108864, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove104), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-575915886206089145883194014207) 5070602400912917605986812821504, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove101), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-952773) 8388608, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-367189254625491146893993738745570009) 12144133315005644969679264602004652032, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1289957) 33554432, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-7121779) 67108864, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove91), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove127), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-7121779) 67108864, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-102133) 16777216, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove128), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove130), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-102133) 16777216, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-208883) 8388608, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove146), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-378619) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove154), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08864
