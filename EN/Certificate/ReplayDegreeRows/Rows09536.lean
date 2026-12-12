module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09408
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (3070 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (3070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (4094 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (4094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (42478 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (42478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (43006 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (43006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (59326 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (59326 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[24]? = some ⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[28]? = some ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[29]? = some ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[30]? = some ⟨6, 1022, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[31]? = some ⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[32]? = some ⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[33]? = some ⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[35]? = some ⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[36]? = some ⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[37]? = some ⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[38]? = some ⟨6, 1022, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[39]? = some ⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[43]? = some ⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[44]? = some ⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[45]? = some ⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 3070, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[12]? = some ⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[13]? = some ⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[14]? = some ⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[15]? = some ⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[16]? = some ⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[17]? = some ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[7]? = some ⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[8]? = some ⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[7]? = some ⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[8]? = some ⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[9]? = some ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[10]? = some ⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[8]? = some ⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[9]? = some ⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[10]? = some ⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[11]? = some ⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[5]? = some ⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-923179) 33554432, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove141), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove142), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove159), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove160), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove152), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove156), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove161), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove162), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove154), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove158), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (1092847) 67108864, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1843497) 67108864, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove113), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (228039) 16777216, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1670205) 33554432, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove137), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove160), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2255297) 67108864, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove163), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove160), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-5465017) 67108864, #[(⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove148), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (141973) 16777216, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-714539) 67108864, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove113), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (148229) 16777216, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-820725) 67108864, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove137), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-259959) 33554432, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove141), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove142), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-259959) 33554432, #[(⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (752237) 67108864, #[(⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove147), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove144), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove164), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove145), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3922349) 67108864, #[(⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove113), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove147), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove144), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove164), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove145), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (497305) 67108864, #[(⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove146), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09536
