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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys22 : List PatternKey := [⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2875 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2875 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (2937 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (2937 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (3899 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (3899 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (6641 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (6641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7152 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7152 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (7741 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (7741 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7865 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7865 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (39526 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (39526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (40499 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (40499 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (40503 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (40503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (40565 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (40565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (42103 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (58935 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (58935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[176]? = some ⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[178]? = some ⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[182]? = some ⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[186]? = some ⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[55]? = some ⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys247[54]? = some ⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[54]? = some ⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[127]? = some ⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[95]? = some ⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[148]? = some ⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[131]? = some ⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[20]? = some ⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[21]? = some ⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[22]? = some ⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[27]? = some ⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[28]? = some ⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[29]? = some ⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[30]? = some ⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[31]? = some ⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[35]? = some ⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[36]? = some ⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[37]? = some ⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[31]? = some ⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[23]? = some ⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[84]? = some ⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[82]? = some ⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[37]? = some ⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[95]? = some ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[82]? = some ⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[107]? = some ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[89]? = some ⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[121]? = some ⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[101]? = some ⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[95]? = some ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[140]? = some ⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[3]? = some ⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[3]? = some ⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[2]? = some ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[2]? = some ⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[2]? = some ⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (274075) 33554432, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (145569) 67108864, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-114449) 33554432, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove268), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (4889) 2097152, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-367479) 33554432, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-827225) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-563369) 33554432, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (503177) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove258), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (503177) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-17923) 8388608, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove261), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-918153) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-389329) 16777216, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-951677) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove194), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-951677) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1751975) 33554432, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-428833) 67108864, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08416
