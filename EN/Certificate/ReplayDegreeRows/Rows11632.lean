module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6840 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6840 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7864 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7864 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15796 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (42232 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (42232 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44337 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44337 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (58999 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (58999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (59007 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (59007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (111980 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (111980 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (114494 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (114494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (114687 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (114687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (120383 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (120383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1791_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1791[130]? = some ⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[1]? = some ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[2]? = some ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[3]? = some ⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[5]? = some ⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[6]? = some ⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[7]? = some ⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[8]? = some ⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[10]? = some ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[11]? = some ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[7]? = some ⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[8]? = some ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[8]? = some ⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[12]? = some ⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[13]? = some ⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[14]? = some ⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[6]? = some ⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[7]? = some ⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[8]? = some ⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1253525) 67108864, #[(⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove141), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove132), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove142), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove133), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove138), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove134), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove140), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove135), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-6167373) 67108864, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (58619) 33554432, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove176), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (3069867) 67108864, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove192), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove195), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove196), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove199), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (58619) 33554432, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove176), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-6167373) 67108864, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (3069867) 67108864, #[(⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove192), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove195), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove196), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove199), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2767939) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove200), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-4811815) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove203), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove176), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-4811815) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove203), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove176), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-6539243) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove200), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove205), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove193), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove206), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove207), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove208), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove209), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove210), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1371361) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove203), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove211), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove206), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove207), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove212), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove209), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove210), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1371361) 33554432, #[(⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove203), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove211), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove180), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove206), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove207), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove183), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove212), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove189), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove209), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove210), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1413977) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove213), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove214), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1413977) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove213), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove214), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-7068881) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove215), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove192), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove216), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove207), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove196), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove218), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove210), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11632
