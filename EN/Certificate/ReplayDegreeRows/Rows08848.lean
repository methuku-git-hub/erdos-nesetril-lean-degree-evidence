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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys8 : List PatternKey := [⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4060 : ActiveMask 4) ReplayCompact.Counts6.actions114 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions114 ReplayCompact.Counts6.actionsOK114 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6579, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (6579 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (6579 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7084 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7860 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7860 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (15292 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (15292 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (40562 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (40562 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (42478 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (42478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (43893 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44856 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44856 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48886 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48886 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[46]? = some ⟨5, 126, 1, 5, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[48]? = some ⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[52]? = some ⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[26]? = some ⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys510[15]? = some ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[19]? = some ⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[45]? = some ⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[46]? = some ⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[47]? = some ⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[48]? = some ⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[49]? = some ⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[51]? = some ⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[52]? = some ⟨6, 954, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[53]? = some ⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[54]? = some ⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[26]? = some ⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[84]? = some ⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[101]? = some ⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[28]? = some ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[58]? = some ⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[18]? = some ⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[22]? = some ⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[67]? = some ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[75]? = some ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[102]? = some ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 6579, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 6579, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-312629) 16777216, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove101), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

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
  replayPatternAt 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (71649930399741623337451818187) 20282409603651670423947251286016, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-24620646641631636364329726854411401) 659827349225996142231851978836672512, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (1114513) 16777216, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3794645) 67108864, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove104), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (800243) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove95), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove106), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (800243) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove95), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove106), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-828345) 8388608, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove17), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove108), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove109), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-841073) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove28), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove111), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-841073) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove28), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove111), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1762905297843525031455902187253) 35494216806390423241907689750528, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove113), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-3333121) 67108864, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove113), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-120851082359262741298620752901) 20282409603651670423947251286016, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove117), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove118), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove119), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove120), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3321674940984489607654264615703) 141976867225561692967630759002112, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove123), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove118), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove124), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove120), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (44239610901864986866889061901) 5070602400912917605986812821504, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove126), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (146377) 16777216, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove126), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08848
