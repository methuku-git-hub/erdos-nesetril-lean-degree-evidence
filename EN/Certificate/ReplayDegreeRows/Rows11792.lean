module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11712
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (6843 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7867 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7867 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (15799 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (15799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (41958 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (41958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 44281, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (44281 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 44343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (44343 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44470, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (48563 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (48563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 48567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (48567 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (48567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48625 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48625 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 111980, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (111980 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (111980 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (111989 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (111989 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (111990 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (111990 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (112118 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (112118 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (114037 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (114037 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (114166 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (114166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (120568 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (120568 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (120569 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (120569 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (120570 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (120570 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[41]? = some ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[42]? = some ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[43]? = some ⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[48]? = some ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[49]? = some ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[50]? = some ⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[51]? = some ⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[52]? = some ⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[53]? = some ⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[55]? = some ⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[56]? = some ⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[57]? = some ⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[58]? = some ⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[59]? = some ⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[60]? = some ⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1883[65]? = some ⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 44281, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 44343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 44467, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44470, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 44537, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 44537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 44538, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 44538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 48567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 48625, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[6]? = some ⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 111980, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 111990, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 111990, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[5]? = some ⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[5]? = some ⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[6]? = some ⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[6]? = some ⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 120569, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[5]? = some ⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 120571, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[6]? = some ⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target213 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target214 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target215 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target216 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target217 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3113691) 67108864, #[(⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove156), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove118), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove133), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove122), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove137), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove157), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1197857) 33554432, #[(⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove144), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove120), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove134), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove122), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove145), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove157), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-3303283) 67108864, #[(⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove146), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove124), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove155), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove137), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove145), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove157), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1189333) 67108864, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove84), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove85), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove86), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3557453) 67108864, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove116), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove85), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove117), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove118), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove120), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove152), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove124), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-584273) 16777216, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove132), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove86), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove117), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove133), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove134), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove137), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-4222155) 67108864, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove140), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove118), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove133), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove152), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove137), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove143), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1723549) 33554432, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove144), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove120), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove134), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove152), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove153), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove158), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove143), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-503297) 16777216, #[(⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43878, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove146), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove124), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove137), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove158), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove143), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (625293) 67108864, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove84), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove85), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove86), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1134699) 67108864, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove116), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove85), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove117), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove118), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove149), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove122), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove123), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove124), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-453705) 8388608, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove132), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove86), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove117), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove133), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove134), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove123), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove136), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove150), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (858885) 67108864, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove140), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove118), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove133), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove119), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove122), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove123), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove150), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove154), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (51683) 16777216, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove144), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove149), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove134), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove121), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove141), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove122), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove135), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove123), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove159), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove154), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-614469) 16777216, #[(⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120568, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove83), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove146), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove124), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove136), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove125), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove142), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove126), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove150), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove127), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove159), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove128), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove138), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove129), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove154), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove130), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove139), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove131), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-823161) 33554432, #[(⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove147), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove84), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove85), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove86), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove87), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove88), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove89), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove90), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove91), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove92), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove93), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove94), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove95), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove96), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove97), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove98), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove99), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove100), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove101), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove102), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove103), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove104), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove105), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove106), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove107), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove108), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove109), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove110), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove111), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove112), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove113), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove114), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows11712.maskMove115)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11792
