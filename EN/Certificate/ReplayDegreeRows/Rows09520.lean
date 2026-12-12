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

namespace EN.Certificate.ReplayDegreeRows.Rows09520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (3070 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (3070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 4094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (4094 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (4094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (8190 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (8190 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (40694 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (40694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (40958 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (40958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (42478 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (42478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (43006 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (43006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (59326 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (59326 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (65468 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (65468 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[12]? = some ⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[13]? = some ⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[14]? = some ⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[15]? = some ⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[16]? = some ⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[19]? = some ⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[20]? = some ⟨6, 1022, 1, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[21]? = some ⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[22]? = some ⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[24]? = some ⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[25]? = some ⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1022[26]? = some ⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 4094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 4094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[6]? = some ⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-383127) 8388608, #[(⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove113), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove147), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove144), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-690267) 33554432, #[(⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-126829) 4194304, #[(⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove137), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-386227) 33554432, #[(⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove142), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove147), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove144), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-399209) 8388608, #[(⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove148), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove121), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-245443) 67108864, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove149), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-245443) 67108864, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-989825) 67108864, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (57959) 8388608, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove80), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove137), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove115), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove86), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove116), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove139), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove123), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove102), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove124), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-122029) 8388608, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove141), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove142), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove117), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove138), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove94), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove120), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove125), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove140), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove110), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def row10 : WeightedRow := ⟨mkRat (-122029) 8388608, #[(⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1368073) 67108864, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove150), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove152), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove153), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove154), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1368073) 67108864, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove150), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove81), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove82), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove85), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove152), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove97), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove98), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove101), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove153), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove154), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-38173) 16777216, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove150), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove155), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove156), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove157), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove158), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-38173) 16777216, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove150), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove129), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove83), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove114), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove84), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove130), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove87), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove155), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove88), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove156), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove133), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove99), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove122), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove100), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove134), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove157), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove104), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove158), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-923179) 33554432, #[(⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61374, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61438, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65468, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove141), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove142), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove89), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove159), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove90), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove131), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove91), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove118), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove92), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove160), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove93), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove119), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove152), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove132), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove95), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove156), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove96), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove143), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove105), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove161), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove106), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove135), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove107), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove126), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove108), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove162), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove127), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove154), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove136), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove111), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove158), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09408.maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09520
