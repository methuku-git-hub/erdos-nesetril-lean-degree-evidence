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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys8 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK8 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK9 : sharedTargetsWithActionsOK (4061 : ActiveMask 4) ReplayCompact.Counts6.actions115 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsWithActionsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions115 ReplayCompact.Counts6.actionsOK115 _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (4095 : ActiveMask 4) ReplayCompact.Counts6.actions117 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions117 ReplayCompact.Counts6.actionsOK117 _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (3963 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (3963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (6643 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (6643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7861 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7861 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (8125 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (8125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (39654 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (39654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (40563 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (40563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (42479 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (42479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (61176 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (61176 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[3]? = some ⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[13]? = some ⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[14]? = some ⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[17]? = some ⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[21]? = some ⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[8]? = some ⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[19]? = some ⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys511[5]? = some ⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[1]? = some ⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[2]? = some ⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[3]? = some ⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[4]? = some ⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[7]? = some ⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[8]? = some ⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[9]? = some ⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[10]? = some ⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[13]? = some ⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[1]? = some ⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[9]? = some ⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[20]? = some ⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[28]? = some ⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[33]? = some ⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[1]? = some ⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[7]? = some ⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1023[12]? = some ⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[1]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[2]? = some ⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[8]? = some ⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[13]? = some ⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[1]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[2]? = some ⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[15]? = some ⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[20]? = some ⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[28]? = some ⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[33]? = some ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-378619) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove154), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-157869) 33554432, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove159), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-157869) 33554432, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-191873) 16777216, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (88489) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (316915) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (316915) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-97041) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-91439) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove224), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-100537) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (8853) 1048576, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove226), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (8853) 1048576, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (82221) 16777216, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-532827) 33554432, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-56427) 8388608, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (125247) 67108864, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08880
