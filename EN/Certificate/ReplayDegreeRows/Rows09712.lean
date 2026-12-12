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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09600
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys11 : List PatternKey := [⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK11 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (7100 : ActiveMask 4) ReplayCompact.Counts6.actions144 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (7101 : ActiveMask 4) ReplayCompact.Counts6.actions145 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions145 ReplayCompact.Counts6.actionsOK145 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (6581 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (6581 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (6829 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (6892 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (6892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7093 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7093 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7094 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (15277 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (15277 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42219 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42219 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (43884 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (43884 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (43888 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (43888 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (43891 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (43891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (43894 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (43894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (43900 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44348 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48045 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48053 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48053 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48690 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48690 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (111595 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (111595 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (111980 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (111980 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (111981 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (111981 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (111982 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (111982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (111988 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (111988 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (111989 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (111989 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (111990 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (111990 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (111998 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (111998 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[36]? = some ⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[38]? = some ⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[41]? = some ⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[45]? = some ⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[50]? = some ⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[91]? = some ⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[105]? = some ⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[16]? = some ⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[37]? = some ⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[58]? = some ⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[136]? = some ⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[150]? = some ⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[12]? = some ⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[29]? = some ⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[8]? = some ⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[34]? = some ⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[47]? = some ⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[13]? = some ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[14]? = some ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[15]? = some ⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[20]? = some ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[21]? = some ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[22]? = some ⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[23]? = some ⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[24]? = some ⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[25]? = some ⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1749[32]? = some ⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[14]? = some ⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[20]? = some ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[34]? = some ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[12]? = some ⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[19]? = some ⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[82]? = some ⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[201]? = some ⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[22]? = some ⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[87]? = some ⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[94]? = some ⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[114]? = some ⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[22]? = some ⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[43]? = some ⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[127]? = some ⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[225]? = some ⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[10]? = some ⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[16]? = some ⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[84]? = some ⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[144]? = some ⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[3]? = some ⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[3]? = some ⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-2170363) 33554432, #[(⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove186), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove134), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove164), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove135), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove179), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove136), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove165), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove137), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove187), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove142), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove168), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove181), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove202), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove150), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove172), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove201), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove176), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2133205) 67108864, #[(⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove190), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove138), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove166), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove139), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove180), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove140), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove167), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove141), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove187), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove142), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove168), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove181), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove191), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove154), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove174), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove184), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove176), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1142243) 33554432, #[(⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove192), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove146), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove170), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove147), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove182), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove148), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove171), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove149), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove202), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove150), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove172), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove201), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove191), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove154), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove174), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove184), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove176), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-339267) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove98), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove99), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove100), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove101), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove102), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove103), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove104), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove203), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove194), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove108), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove204), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove196), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (143895) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove114), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove115), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove116), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove117), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove205), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove119), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove120), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove121), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove99), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove101), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove103), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove194), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (157381) 16777216, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove122), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove116), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove123), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove117), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove124), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove120), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove125), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove121), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove102), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove103), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove104), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove204), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove196), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (1897775) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove126), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove115), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove123), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove117), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove127), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove119), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove125), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove121), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove100), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove101), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove104), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove108), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove196), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (517023) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove128), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove205), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove127), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove119), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove124), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove120), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove125), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove121), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove203), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove194), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove108), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove204), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove196), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (142793) 16777216, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove130), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove131), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove132), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove133), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove134), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove135), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove136), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove137), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove138), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove139), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove140), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove141), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove142), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove146), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove147), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove148), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove149), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove150), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove154), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1268695) 67108864, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove162), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove131), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove163), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove133), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove164), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove135), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove165), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove137), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove139), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove167), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove141), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove168), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove170), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove147), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove171), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove149), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove172), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove206), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove200), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-838825) 33554432, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove132), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove163), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove133), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove179), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove136), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove165), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove137), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove180), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove140), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove167), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove141), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove181), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove148), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove171), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove149), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove184), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1705277) 67108864, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove186), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove134), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove164), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove135), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove179), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove136), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove165), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove137), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove187), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove142), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove168), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove181), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove202), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove150), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove172), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove200), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2317131) 67108864, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove190), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove138), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove166), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove139), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove180), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove140), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove167), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove141), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove187), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove142), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove168), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove143), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove181), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove144), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove169), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove145), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove191), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove154), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove206), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove184), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove200), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2443115) 33554432, #[(⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove129), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove192), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove146), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove170), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove147), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove148), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove171), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove149), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove202), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove150), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove172), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove152), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove173), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove153), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove191), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove154), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove206), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove155), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove184), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove156), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove175), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove157), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove189), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove158), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove200), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove159), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove185), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove160), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove161)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (990407) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove98), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove99), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove100), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove101), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove102), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove103), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove104), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove106), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove107), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove108), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove112), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (45537) 4194304, #[(⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove97), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove114), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove115), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove116), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove117), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove118), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove119), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove120), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove121), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove99), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove101), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove103), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove105), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove107), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove109), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove111), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09600.maskMove113)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows09712
