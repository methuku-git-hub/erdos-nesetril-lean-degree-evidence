module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08448
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2878 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (3064 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (3064 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (3902 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (3902 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7089 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7089 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7741 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7741 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7866 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (39538 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (39538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (40510 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (40510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (40562 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (40562 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (40572 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (40572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (42109 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (42422 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (42422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (42430 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (42430 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44349 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48754 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48754 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48764 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (59004 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (59004 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (59005 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (59005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (59325 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (59325 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (59326 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (59326 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[1]? = some ⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[7]? = some ⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[8]? = some ⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[9]? = some ⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[10]? = some ⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[12]? = some ⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[13]? = some ⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[14]? = some ⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[15]? = some ⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[16]? = some ⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[17]? = some ⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[23]? = some ⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[24]? = some ⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 7866, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[8]? = some ⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[9]? = some ⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[10]? = some ⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 44474, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 44474, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[9]? = some ⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[10]? = some ⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[9]? = some ⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[10]? = some ⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 48702, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 48764, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[6]? = some ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[6]? = some ⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[6]? = some ⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3348169) 67108864, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove201), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove202), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove198), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove203), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-3348169) 67108864, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2930363) 67108864, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove141), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove157), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-9941895) 67108864, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove173), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove181), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-537) 16777216, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove204), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove189), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove190), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove193), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-537) 16777216, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2311307) 33554432, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove201), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove202), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove198), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove203), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-2311307) 33554432, #[(⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59133, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-999167) 33554432, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove141), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove157), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1912689) 33554432, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove173), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove181), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-3352135) 67108864, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove189), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1371141) 67108864, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove197), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove198), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove199), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-4175349) 67108864, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove202), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove198), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove203), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3697759) 67108864, #[(⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove205), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove157), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove181), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove193), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove199), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove203), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3040771) 33554432, #[(⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove141), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove157), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1929835) 67108864, #[(⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove173), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove181), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08576
