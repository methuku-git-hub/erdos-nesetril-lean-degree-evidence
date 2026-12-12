module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08448
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys29 : List PatternKey := [⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (2875 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (2875 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (2937 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (2937 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (3899 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (3899 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6641, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (6641 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (6641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7152 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7152 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (7741 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (7741 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (7865 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (7865 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (39526 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (39526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (39666 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (39666 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (40499 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (40499 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (40503 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (40503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (40565 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (40565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (42103 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44009 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44009 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (48695 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (48695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (58935 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (58935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (59126 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (59126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[143]? = some ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[155]? = some ⟨5, 63, 1, 5, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[157]? = some ⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[160]? = some ⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[164]? = some ⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[169]? = some ⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[106]? = some ⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[124]? = some ⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[188]? = some ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[77]? = some ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[158]? = some ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[65]? = some ⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[77]? = some ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[112]? = some ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys127[48]? = some ⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys247[43]? = some ⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys255[47]? = some ⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[43]? = some ⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[106]? = some ⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[48]? = some ⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys703[74]? = some ⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[92]? = some ⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[120]? = some ⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[86]? = some ⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[112]? = some ⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[79]? = some ⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[80]? = some ⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[81]? = some ⟨6, 923, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[82]? = some ⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[83]? = some ⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[84]? = some ⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[88]? = some ⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[89]? = some ⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[90]? = some ⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys923[91]? = some ⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys927[79]? = some ⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[71]? = some ⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[144]? = some ⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[42]? = some ⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[30]? = some ⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[74]? = some ⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[75]? = some ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[86]? = some ⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[156]? = some ⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[82]? = some ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1887[114]? = some ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[100]? = some ⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[184]? = some ⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[94]? = some ⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[133]? = some ⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[88]? = some ⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[133]? = some ⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 6641, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 6641, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[3]? = some ⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[3]? = some ⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[3]? = some ⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[3]? = some ⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[3]? = some ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (1514557) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove129), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (66037) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-636911) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove119), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3916977) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-218865) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (38713) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-266495) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-469453) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove131), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove132), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2419021) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove132), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-5457909) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (217795) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1485201) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-526361) 8388608, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1715305) 67108864, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (272769) 33554432, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3147949) 33554432, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08512
