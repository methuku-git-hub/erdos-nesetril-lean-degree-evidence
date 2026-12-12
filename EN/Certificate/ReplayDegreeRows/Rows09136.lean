module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09024
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (2941 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (3965 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (3965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7154 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7154 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7805 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7867 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7867 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40565 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40573 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (40699 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (40699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (42219 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (42219 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (42235 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (42493 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (42493 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44406 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44406 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44537 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (48825 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (48825 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (59131 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (59131 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[46]? = some ⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[47]? = some ⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[48]? = some ⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[49]? = some ⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[52]? = some ⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[53]? = some ⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[54]? = some ⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[55]? = some ⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[56]? = some ⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[57]? = some ⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[59]? = some ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[60]? = some ⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[61]? = some ⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[62]? = some ⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys957[63]? = some ⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[5]? = some ⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (207677) 16777216, #[(⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove153), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove155), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (168501) 8388608, #[(⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove127), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-4347079) 67108864, #[(⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove157), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1419717) 33554432, #[(⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove143), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove144), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-1419717) 33554432, #[(⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (840547) 33554432, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove95), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (615273) 33554432, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove153), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove155), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-21189) 8388608, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove127), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (238695) 67108864, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove157), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-445019) 67108864, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove144), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-56869) 8388608, #[(⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove159), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove155), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-264291) 33554432, #[(⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove95), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove111), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (55997) 33554432, #[(⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove153), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove96), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove155), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove112), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-76683) 67108864, #[(⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove127), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove97), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove128), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove98), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove135), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove113), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove136), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove114), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (1402167) 67108864, #[(⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove152), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove157), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove99), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove154), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove100), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove129), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove101), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove130), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove102), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove158), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove115), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove156), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove116), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove137), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove117), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove138), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove118), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨957, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-618661) 33554432, #[(⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove143), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove144), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove103), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove145), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove104), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove131), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove105), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove132), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove106), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove107), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove147), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove133), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove110), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove148), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove119), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove149), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove120), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove139), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove121), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove140), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove122), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove150), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove123), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove151), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove124), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove141), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove125), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove142), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09024.maskMove126)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00957.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09136
